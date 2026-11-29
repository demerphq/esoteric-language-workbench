//! Ordinary scalar binding experiment, not a Perl VM or a threaded backend.
//! Compile with rustc --edition=2024 -O; use --test for the reference checks.
use std::cell::{Cell, RefCell};
use std::hint::black_box;
use std::rc::Rc;
#[cfg(test)]
use std::rc::Weak;
use std::sync::Arc;
use std::time::Instant;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Counts {
    allocated: usize,
    released: usize,
    visited: usize,
    live: usize,
    peak: usize,
    copied_bytes: usize,
}
thread_local! { static COUNTS: Cell<Counts> = Cell::new(Counts::default()); }
fn count(f: impl FnOnce(&mut Counts)) {
    COUNTS.with(|counter| {
        let mut counts = counter.get();
        f(&mut counts);
        counter.set(counts);
    });
}
fn counts() -> Counts {
    COUNTS.with(Cell::get)
}

struct Scalar {
    id: usize,
    bytes: RefCell<Arc<Vec<u8>>>,
}
impl Scalar {
    fn new(id: usize, bytes: Vec<u8>) -> Rc<Self> {
        Rc::new(Self {
            id,
            bytes: RefCell::new(Arc::new(bytes)),
        })
    }
    fn copy_value(id: usize, source: &Self) -> Rc<Self> {
        Rc::new(Self {
            id,
            bytes: RefCell::new(source.bytes.borrow().clone()),
        })
    }
    fn write(&self, byte: u8) {
        let mut backing = self.bytes.borrow_mut();
        if Arc::strong_count(&backing) > 1 {
            count(|c| c.copied_bytes += backing.len());
        }
        Arc::make_mut(&mut backing).fill(byte);
    }
}

type Link = Option<Rc<Node>>;
enum Node {
    Branch([Link; 2]),
    Leaf(Rc<Scalar>),
}
impl Node {
    fn retain(node: Self) -> Rc<Self> {
        count(|c| {
            c.allocated += 1;
            c.live += 1;
            c.peak = c.peak.max(c.live);
        });
        Rc::new(node)
    }
}
impl Drop for Node {
    fn drop(&mut self) {
        count(|c| {
            c.released += 1;
            c.live -= 1;
        });
    }
}
fn get(root: &Link, key: u64, depth: u32) -> Option<&Rc<Scalar>> {
    count(|c| c.visited += 1);
    match root.as_deref()? {
        Node::Leaf(cell) => {
            assert_eq!(depth, 64);
            Some(cell)
        }
        Node::Branch(children) => get(
            &children[((key >> (63 - depth)) & 1) as usize],
            key,
            depth + 1,
        ),
    }
}
fn put(root: &Link, key: u64, depth: u32, value: Option<Rc<Scalar>>) -> Link {
    count(|c| c.visited += 1);
    if depth == 64 {
        return value.map(|cell| Node::retain(Node::Leaf(cell)));
    }
    let mut children = match root.as_deref() {
        Some(Node::Branch(children)) => children.clone(),
        None => [None, None],
        Some(Node::Leaf(_)) => unreachable!(),
    };
    let side = ((key >> (63 - depth)) & 1) as usize;
    children[side] = put(&children[side], key, depth + 1, value);
    if children.iter().all(Option::is_none) {
        None
    } else {
        Some(Node::retain(Node::Branch(children)))
    }
}

#[derive(Default)]
struct Task {
    root: Link,
    saved: Vec<(u64, Option<Rc<Scalar>>)>,
}
impl Task {
    fn inherit_bindings(&self) -> Self {
        Self {
            root: self.root.clone(),
            saved: vec![],
        }
    }
    fn localize(&mut self, key: u64, cell: Rc<Scalar>) {
        self.saved.push((key, get(&self.root, key, 0).cloned()));
        self.root = put(&self.root, key, 0, Some(cell));
    }
    fn leave(&mut self) -> bool {
        let Some((key, previous)) = self.saved.pop() else {
            return false;
        };
        self.root = put(&self.root, key, 0, previous);
        true
    }
}
fn random(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn restoration_memory(keys: u64, roots: usize, dispersed: bool) -> (usize, usize, usize, usize) {
    let key_at = |index: u64| {
        if dispersed {
            index.wrapping_mul(0x9e37_79b9_7f4a_7c15)
        } else {
            index
        }
    };
    assert_eq!(counts().live, 0);
    let mut peer = Task::default();
    for key in 0..keys {
        peer.root = put(
            &peer.root,
            key_at(key),
            0,
            Some(Scalar::new(key as usize, vec![b'o'])),
        );
    }
    let mut tasks: Vec<_> = (1..roots).map(|_| peer.inherit_bindings()).collect();
    let before = counts().live;
    let mut stages = [0; 2];
    for stage in &mut stages {
        for task in &mut tasks {
            for key in 0..keys {
                task.localize(key_at(key), Scalar::new(keys as usize, vec![b't']));
                assert!(task.leave());
            }
            assert!(task.saved.is_empty());
            for key in 0..keys {
                assert!(Rc::ptr_eq(
                    get(&task.root, key_at(key), 0).unwrap(),
                    get(&peer.root, key_at(key), 0).unwrap()
                ));
            }
        }
        *stage = counts().live;
    }
    assert_eq!(stages[0], before * roots);
    assert_eq!(stages[1], stages[0]);
    drop(tasks);
    let peer_only = counts().live;
    assert_eq!(peer_only, before);
    drop(peer);
    assert_eq!(counts().live, 0);
    assert_eq!(counts().allocated, counts().released);
    (before, stages[0], stages[1], peer_only)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};

    #[derive(Clone, Default)]
    struct Reference {
        bindings: BTreeMap<u64, usize>,
        saved: Vec<(u64, Option<usize>)>,
    }
    fn allocate(
        registry: &mut Vec<Weak<Scalar>>,
        values: &mut Vec<Vec<u8>>,
        byte: u8,
    ) -> Rc<Scalar> {
        let cell = Scalar::new(registry.len(), vec![byte; 32]);
        registry.push(Rc::downgrade(&cell));
        values.push(vec![byte; 32]);
        cell
    }
    fn check(
        tasks: &[Task],
        reference: &[Reference],
        escaped: &[Rc<Scalar>],
        expected_escaped: &[usize],
        registry: &[Weak<Scalar>],
        values: &[Vec<u8>],
    ) {
        let mut live = BTreeSet::new();
        for (task, model) in tasks.iter().zip(reference) {
            for key in 0..16 {
                let actual = get(&task.root, key, 0);
                assert_eq!(
                    actual.map(|cell| cell.id),
                    model.bindings.get(&key).copied()
                );
                if let Some(cell) = actual {
                    assert_eq!(**cell.bytes.borrow(), values[cell.id]);
                }
            }
            assert_eq!(
                task.saved
                    .iter()
                    .map(|(key, old)| (*key, old.as_ref().map(|c| c.id)))
                    .collect::<Vec<_>>(),
                model.saved
            );
            live.extend(model.bindings.values().copied());
            live.extend(model.saved.iter().filter_map(|(_, old)| *old));
        }
        assert_eq!(
            escaped.iter().map(|cell| cell.id).collect::<Vec<_>>(),
            expected_escaped
        );
        live.extend(expected_escaped.iter().copied());
        for (id, weak) in registry.iter().enumerate() {
            assert_eq!(weak.upgrade().is_some(), live.contains(&id), "scalar {id}");
        }
    }
    #[test]
    fn randomized_identity_and_liveness_match_independent_map_stack() {
        let (mut tasks, mut reference) = (vec![Task::default()], vec![Reference::default()]);
        let (mut registry, mut values, mut escaped, mut expected_escaped) =
            (vec![], vec![], vec![], vec![]);
        let mut seed = 0xd179_20c3_594a_713b;
        for _ in 0..6000 {
            let who = random(&mut seed) as usize % tasks.len();
            let key = random(&mut seed) % 16;
            let byte = random(&mut seed) as u8;
            match random(&mut seed) % 8 {
                0 => {
                    let cell = allocate(&mut registry, &mut values, byte);
                    let previous = reference[who].bindings.get(&key).copied();
                    reference[who].saved.push((key, previous));
                    reference[who].bindings.insert(key, cell.id);
                    tasks[who].localize(key, cell);
                }
                1 => {
                    let previous = reference[who].saved.pop();
                    assert_eq!(tasks[who].leave(), previous.is_some());
                    if let Some((key, old)) = previous {
                        if let Some(id) = old {
                            reference[who].bindings.insert(key, id);
                        } else {
                            reference[who].bindings.remove(&key);
                        }
                    }
                }
                2 => {
                    let cell = allocate(&mut registry, &mut values, byte);
                    reference[who].bindings.insert(key, cell.id);
                    tasks[who].root = put(&tasks[who].root, key, 0, Some(cell));
                }
                3 => {
                    if let Some(cell) = get(&tasks[who].root, key, 0) {
                        cell.write(byte);
                        values[cell.id].fill(byte);
                    }
                }
                4 => {
                    if let Some(cell) = get(&tasks[who].root, key, 0) {
                        escaped.push(cell.clone());
                        expected_escaped.push(cell.id);
                    }
                }
                5 => {
                    escaped.pop();
                    expected_escaped.pop();
                }
                6 if tasks.len() < 8 => {
                    tasks.push(tasks[who].inherit_bindings());
                    reference.push(Reference {
                        bindings: reference[who].bindings.clone(),
                        saved: vec![],
                    });
                }
                7 if tasks.len() > 1 => {
                    tasks.remove(who);
                    reference.remove(who);
                }
                _ => {}
            }
            check(
                &tasks,
                &reference,
                &escaped,
                &expected_escaped,
                &registry,
                &values,
            );
        }
        drop(tasks);
        drop(escaped);
        assert!(registry.iter().all(|weak| weak.upgrade().is_none()));
        assert_eq!(counts().live, 0);
    }
    #[test]
    fn aliases_write_through_but_value_copies_share_then_detach_backing() {
        let original = Scalar::new(0, vec![b'a'; 8192]);
        let alias = original.clone();
        let copy = Scalar::copy_value(1, &original);
        assert!(Arc::ptr_eq(&original.bytes.borrow(), &copy.bytes.borrow()));
        let before = counts();
        alias.write(b'b');
        assert_eq!(original.bytes.borrow()[0], b'b');
        assert_eq!(copy.bytes.borrow()[0], b'a');
        assert_eq!(counts().copied_bytes - before.copied_bytes, 8192);
    }
    #[test]
    fn root_alias_acquisition_does_not_clone_descendants() {
        let mut first = Task::default();
        first.root = put(&first.root, 7, 0, Some(Scalar::new(0, vec![b'a'])));
        let weak = Rc::downgrade(get(&first.root, 7, 0).unwrap());
        let before = counts();
        let second = first.inherit_bindings();
        assert_eq!(counts(), before);
        drop(first);
        assert!(weak.upgrade().is_some());
        assert_eq!(counts(), before);
        drop(second);
        assert!(weak.upgrade().is_none());
        assert_eq!(counts().live, 0);
    }

    #[test]
    fn independent_unwind_keeps_unrelated_edits_and_escaped_temporary() {
        let original = Scalar::new(0, vec![b'o']);
        let mut first = Task::default();
        first.root = put(&first.root, 1, 0, Some(original.clone()));
        let mut second = first.inherit_bindings();
        first.localize(1, Scalar::new(1, vec![b't']));
        let escaped = get(&first.root, 1, 0).unwrap().clone();
        let weak = Rc::downgrade(&escaped);
        second.localize(1, Scalar::new(2, vec![b's']));
        first.root = put(&first.root, 2, 0, Some(Scalar::new(3, vec![b'u'])));
        assert!(first.leave());
        assert_eq!(get(&first.root, 1, 0).unwrap().id, 0);
        assert_eq!(get(&first.root, 2, 0).unwrap().id, 3);
        assert_eq!(get(&second.root, 1, 0).unwrap().id, 2);
        assert!(weak.upgrade().is_some());
        drop(escaped);
        assert!(weak.upgrade().is_none());
        original.write(b'w');
        assert!(second.leave());
        assert_eq!(get(&second.root, 1, 0).unwrap().bytes.borrow()[0], b'w');
        drop(first);
        drop(second);
        assert_eq!(counts().live, 0);
    }

    #[test]
    fn restored_bindings_can_retain_one_private_tree_per_task() {
        restoration_memory(32, 4, false);
        restoration_memory(32, 4, true);
    }
}

fn main() {
    if std::env::args().any(|argument| argument == "--restoration-memory") {
        println!(
            "layout,keys,roots,live_before,live_after_sweep,live_after_second_sweep,live_peer_only,live_final"
        );
        for dispersed in [false, true] {
            for keys in [16, 256, 4096] {
                for roots in [2, 4, 8] {
                    let (before, first, second, peer) = restoration_memory(keys, roots, dispersed);
                    let layout = if dispersed { "dispersed" } else { "clustered" };
                    println!("{layout},{keys},{roots},{before},{first},{second},{peer},0");
                }
            }
        }
        return;
    }
    // Exercise COW separately from view-selection measurements.
    let scalar = Scalar::new(0, vec![b'a'; 8192]);
    let copied = Scalar::copy_value(1, &scalar);
    assert!(Arc::ptr_eq(&scalar.bytes.borrow(), &copied.bytes.borrow()));
    scalar.write(b'b');
    assert_eq!(copied.bytes.borrow()[0], b'a');
    drop(scalar);
    drop(copied);
    COUNTS.with(|counter| counter.set(Counts::default()));
    println!(
        "layout,keys,roots,local_depth,switch_ns_min,switch_ns_median,switch_ns_max,switch_lookup_ns,single_lookup_ns,root_alias_ns,local_enter_ns,local_leave_ns,final_drop_ns,edit_node_visits,edit_nodes_allocated,edit_nodes_released,edit_bytes_copied,live_before_drop,peak_nodes"
    );
    for dispersed in [false, true] {
        let key_at = |index: u64| {
            if dispersed {
                index.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            } else {
                index
            }
        };
        let layout = if dispersed { "dispersed" } else { "clustered" };
        for keys in [16, 256, 4096] {
            for roots in [2, 16, 64] {
                for depth in [0, 8, 64] {
                    let mut first = Task::default();
                    for key in 0..keys {
                        first.root = put(
                            &first.root,
                            key_at(key),
                            0,
                            Some(Scalar::new(key as usize, vec![b'a'; 64])),
                        );
                    }
                    let mut tasks: Vec<_> = (0..roots).map(|_| first.inherit_bindings()).collect();
                    drop(first);
                    for task in &mut tasks {
                        for local in 0..depth {
                            task.localize(
                                key_at(local % keys),
                                Scalar::new((keys + local) as usize, vec![b't'; 64]),
                            );
                        }
                    }
                    let mut seed = 0x19ac_4237_8372_5681;
                    let indices: Vec<_> = (0..8192)
                        .map(|_| random(&mut seed) as usize % roots)
                        .collect();
                    let before = counts();
                    let mut times = Vec::new();
                    for _ in 0..7 {
                        let start = Instant::now();
                        for iteration in 0..200_000 {
                            let selected = black_box(indices[iteration % indices.len()]);
                            black_box(&tasks[selected]);
                        }
                        times.push(start.elapsed().as_nanos() as f64 / 200_000.0);
                    }
                    assert_eq!(
                        counts(),
                        before,
                        "selection must neither traverse nor allocate/drop trie nodes"
                    );
                    times.sort_by(f64::total_cmp);
                    let start = Instant::now();
                    for iteration in 0..20_000 {
                        let selected = black_box(indices[iteration % indices.len()]);
                        black_box(
                            get(
                                &tasks[selected].root,
                                black_box(key_at(iteration as u64 % keys)),
                                0,
                            )
                            .map(|cell| cell.id),
                        );
                    }
                    let lookup = start.elapsed().as_nanos() as f64 / 20_000.0;
                    let start = Instant::now();
                    for iteration in 0..20_000 {
                        black_box(
                            get(&tasks[0].root, black_box(key_at(iteration % keys)), 0)
                                .map(|cell| cell.id),
                        );
                    }
                    let single = start.elapsed().as_nanos() as f64 / 20_000.0;
                    let alias_before = counts();
                    let start = Instant::now();
                    for _ in 0..20_000 {
                        black_box(tasks[0].inherit_bindings());
                    }
                    let alias = start.elapsed().as_nanos() as f64 / 20_000.0;
                    assert_eq!(
                        counts(),
                        alias_before,
                        "root aliases must not touch descendants"
                    );
                    // Untimed accounting pass, independent of wall-clock samples.
                    let edit_before = counts();
                    tasks[0].localize(key_at(0), Scalar::new(keys as usize, vec![b'e'; 64]));
                    assert!(tasks[0].leave());
                    let edit_after = counts();
                    // Equal restored bindings need not recover pointer-equal
                    // shared paths: restoring into the current tree path-copies.
                    let (mut enter_time, mut leave_time) = (0, 0);
                    for iteration in 0..1000 {
                        let cell = Scalar::new((keys + 100) as usize, vec![b'e'; 64]);
                        let start = Instant::now();
                        tasks[0].localize(key_at(iteration % keys), cell);
                        enter_time += start.elapsed().as_nanos();
                        let start = Instant::now();
                        assert!(tasks[0].leave());
                        leave_time += start.elapsed().as_nanos();
                    }
                    let (live, peak) = (counts().live, counts().peak);
                    let start = Instant::now();
                    drop(tasks);
                    let final_drop = start.elapsed().as_nanos();
                    let final_counts = counts();
                    assert_eq!(final_counts.live, 0);
                    assert_eq!(final_counts.allocated, final_counts.released);
                    println!(
                        "{layout},{keys},{roots},{depth},{:.3},{:.3},{:.3},{lookup:.3},{single:.3},{alias:.3},{:.3},{:.3},{final_drop},{},{},{},{},{live},{peak}",
                        times[0],
                        times[3],
                        times[6],
                        enter_time as f64 / 1000.0,
                        leave_time as f64 / 1000.0,
                        edit_after.visited - edit_before.visited,
                        edit_after.allocated - edit_before.allocated,
                        edit_after.released - edit_before.released,
                        edit_after.copied_bytes - edit_before.copied_bytes
                    );
                    COUNTS.with(|counter| counter.set(Counts::default()));
                }
            }
        }
    }
}
