//! Independent bounded VM experiment, not a Lean backend refinement.
//! Logical scalar/object ownership is separate from Arc-backed text storage.
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

type Cell = usize;

#[derive(Debug)]
enum Value {
    Text(Arc<str>),
    Strong,
}

#[derive(Default)]
struct Task {
    view: Vec<Cell>,
    locals: Vec<(usize, Cell)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Request {
    identity: u64,
    ticket: u64,
    owner: usize,
    peer: usize,
    pc: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ack(Request);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Idle,
    Running,
    Waiting(Request),
    Answered(Request),
    Finished,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ticket {
    identity: u64,
    owner: usize,
    argument: Cell,
}

// Intentionally not Clone: parked control moves through the work channels.
// There is no heap, shared-state snapshot or native stack in this capsule.
struct Capsule {
    ticket: u64,
    owner: usize,
    argument: Cell,
    invocation: Option<Cell>,
    arguments: Vec<Cell>,
    pc: usize,
    paused: bool,
    done: bool,
}

struct Heap {
    cells: Vec<Option<Value>>,
    holders: Vec<usize>,
    objects: usize,
    live: bool,
    canonical: Option<Cell>,
    tasks: [Task; 2],
    selected: usize,
    active: Option<Ticket>,
    next_ticket: u64,
    next_request: u64,
    readonly: Vec<Cell>,
    weak_argument: Option<Cell>,
    mode: Mode,
    events: Vec<String>,
}

impl Heap {
    fn new() -> Self {
        Self {
            cells: vec![
                Some(Value::Text(Arc::from("base"))),
                Some(Value::Text(Arc::from("b"))),
                Some(Value::Strong),
                Some(Value::Text(Arc::from("c"))),
            ],
            holders: vec![2, 2, 2, 1],
            objects: 1,
            live: true,
            canonical: Some(3),
            tasks: std::array::from_fn(|_| Task {
                view: vec![0, 1, 2],
                locals: vec![],
            }),
            selected: 0,
            active: None,
            next_ticket: 0,
            next_request: 0,
            readonly: vec![],
            weak_argument: None,
            mode: Mode::Idle,
            events: vec![],
        }
    }

    fn allocate(&mut self, value: Value, holders: usize) -> Cell {
        assert!(holders > 0);
        self.objects += usize::from(matches!(value, Value::Strong));
        let cell = self.cells.len();
        self.cells.push(Some(value));
        self.holders.push(holders);
        cell
    }

    fn text(&self, cell: Cell) -> &str {
        match self.cells[cell].as_ref() {
            Some(Value::Text(text)) => text,
            _ => panic!("actual scalar is not text"),
        }
    }

    fn local_text(&self, task: usize) -> &str {
        self.text(self.tasks[task].view[0])
    }

    fn localize(&mut self, task: usize, text: &str) {
        let saved = self.tasks[task].view[0];
        let fresh = self.allocate(Value::Text(Arc::from(text)), 1);
        self.tasks[task].locals.push((0, saved));
        self.tasks[task].view[0] = fresh;
    }

    fn release(&mut self, cell: Cell) -> Option<Capsule> {
        assert!(self.holders[cell] > 0);
        self.holders[cell] -= 1;
        if self.holders[cell] != 0 {
            return None;
        }
        let value = self.cells[cell]
            .take()
            .expect("held scalar must be occupied");
        if !matches!(value, Value::Strong) {
            return None;
        }
        self.objects -= 1;
        if self.objects != 0 || self.active.is_some() {
            return None;
        }
        let argument = self.allocate(Value::Strong, 2);
        let ticket = Ticket {
            identity: self.next_ticket,
            owner: self.selected,
            argument,
        };
        self.next_ticket = self.next_ticket.checked_add(1).expect("ticket exhaustion");
        self.active = Some(ticket);
        self.readonly.push(argument);
        self.mode = Mode::Running;
        self.events
            .push(format!("D({})", self.text(self.canonical.unwrap())));
        Some(Capsule {
            ticket: ticket.identity,
            owner: ticket.owner,
            argument,
            invocation: Some(argument),
            arguments: vec![argument],
            pc: 0,
            paused: false,
            done: false,
        })
    }

    fn pop(&mut self, task: usize) -> Option<Capsule> {
        self.selected = task;
        let cell = self.tasks[task].view.pop().unwrap();
        self.release(cell)
    }

    fn associated(&self, cap: &Capsule) -> bool {
        self.active
            == Some(Ticket {
                identity: cap.ticket,
                owner: cap.owner,
                argument: cap.argument,
            })
            && !cap.done
    }

    fn tick(&mut self, cap: &mut Capsule) -> Result<(), &'static str> {
        if self.mode != Mode::Running
            || self.selected != cap.owner
            || cap.paused
            || !self.associated(cap)
        {
            return Err("owner is not runnable");
        }
        match cap.pc {
            0 => {
                let cell = *cap.arguments.first().ok_or("missing argument")?;
                assert!(matches!(self.cells[cell], Some(Value::Strong)));
                self.weak_argument = Some(cell);
            }
            1 => {
                while let Some(cell) = cap.arguments.pop() {
                    assert!(self.release(cell).is_none());
                }
            }
            2 => {
                assert!(
                    self.release(cap.invocation.take().ok_or("missing invocation")?)
                        .is_none()
                );
                assert_eq!(self.objects, 0);
                let canonical = self.canonical.take().unwrap();
                assert!(self.release(canonical).is_none());
                self.live = false;
                self.active = None;
                cap.done = true;
                self.mode = Mode::Finished;
            }
            _ => return Err("unsupported instruction"),
        }
        self.events.push(format!("instruction/{}", cap.pc));
        cap.pc += 1;
        Ok(())
    }

    fn request(&mut self, cap: &mut Capsule, peer: usize) -> Result<Request, &'static str> {
        if self.mode != Mode::Running
            || self.selected != cap.owner
            || cap.paused
            || peer >= self.tasks.len()
            || peer == cap.owner
            || !self.associated(cap)
        {
            return Err("cannot request peer");
        }
        let request = Request {
            identity: self.next_request,
            ticket: cap.ticket,
            owner: cap.owner,
            peer,
            pc: cap.pc,
        };
        self.next_request = self
            .next_request
            .checked_add(1)
            .expect("request exhaustion");
        self.events.push(format!(
            "request/{}/{}/{}",
            request.identity,
            cap.pc,
            self.local_text(cap.owner)
        ));
        cap.paused = true;
        self.selected = peer;
        self.mode = Mode::Waiting(request);
        Ok(request)
    }

    fn write_plain(&mut self, cell: Cell, text: &str) -> Result<(), &'static str> {
        if self.readonly.contains(&cell) {
            return Err("readonly scalar");
        }
        match self.cells.get_mut(cell) {
            Some(value @ Some(Value::Text(_))) => *value = Some(Value::Text(Arc::from(text))),
            _ => return Err("not an occupied plain scalar"),
        }
        Ok(())
    }

    fn reply(&mut self, request: Request, text: &str) -> Result<Ack, &'static str> {
        // Compare the actual transport identity, not just the unchanged ticket/PC.
        if self.mode != Mode::Waiting(request) || self.selected != request.peer {
            return Err("stale or unrequested reply");
        }
        let ticket = self.active.ok_or("no active episode")?;
        if ticket.identity != request.ticket || ticket.owner != request.owner {
            return Err("wrong target episode");
        }
        let peer_local = self.local_text(request.peer).to_owned();
        let cell = self.tasks[request.peer].view[1];
        self.write_plain(cell, text)?;
        self.mode = Mode::Answered(request);
        self.events
            .push(format!("reply/{}/{peer_local}", request.identity));
        Ok(Ack(request))
    }

    fn resume(&mut self, cap: &mut Capsule, ack: Ack) -> Result<(), &'static str> {
        let request = ack.0;
        if self.mode != Mode::Answered(request)
            || !cap.paused
            || !self.associated(cap)
            || request.ticket != cap.ticket
            || request.owner != cap.owner
            || request.pc != cap.pc
        {
            return Err("no matching acknowledged continuation");
        }
        self.events.push(format!(
            "resume/{}/{}/{}",
            request.identity,
            cap.pc,
            self.local_text(cap.owner)
        ));
        self.selected = cap.owner;
        cap.paused = false;
        self.mode = Mode::Running;
        Ok(())
    }

    fn guest_return_ready(&self, cap: &Capsule) -> bool {
        self.mode == Mode::Finished && cap.done && self.active.is_none()
    }

    fn leave(&mut self, task: usize) {
        assert_eq!(self.mode, Mode::Finished);
        let (index, saved) = self.tasks[task].locals.pop().unwrap();
        let outgoing = std::mem::replace(&mut self.tasks[task].view[index], saved);
        assert!(self.release(outgoing).is_none());
    }

    // Independent census is verification only, never an operational release path.
    fn validate(&self, cap: Option<&Capsule>) {
        let mut counted = vec![0; self.cells.len()];
        for task in &self.tasks {
            for &cell in &task.view {
                counted[cell] += 1;
            }
            for &(_, cell) in &task.locals {
                counted[cell] += 1;
            }
        }
        if let Some(cell) = self.canonical {
            counted[cell] += 1;
        }
        if let Some(cap) = cap {
            if let Some(cell) = cap.invocation {
                counted[cell] += 1;
            }
            for &cell in &cap.arguments {
                counted[cell] += 1;
            }
        }
        assert_eq!(counted, self.holders);
        for (cell, count) in self.cells.iter().zip(&counted) {
            assert_eq!(cell.is_some(), *count > 0);
        }
        assert_eq!(
            self.objects,
            self.cells
                .iter()
                .filter(|cell| matches!(cell, Some(Value::Strong)))
                .count()
        );
        assert_eq!(self.live, self.objects > 0 || self.active.is_some());
        assert_eq!(self.canonical.is_some(), self.live);
    }
}

fn begin(heap: &mut Heap) -> Capsule {
    heap.validate(None);
    heap.localize(0, "owner-local");
    heap.localize(1, "peer-local");
    assert!(heap.pop(1).is_none());
    let mut cap = heap
        .pop(0)
        .expect("actual last-owner release must dispatch");
    heap.tick(&mut cap).unwrap();
    heap.validate(Some(&cap));
    cap
}

enum Work {
    Begin,
    Reply(Request, &'static str),
    Continue(Capsule, Ack, bool),
    StaleAck(Capsule, Ack),
    IdleProbe,
    Stop,
}

enum Report {
    Parked(Capsule, Request, ThreadId),
    Replied(Ack),
    Rejected,
    StaleRejected(Capsule),
    Idle,
    Finished(Vec<String>, ThreadId),
}

fn worker(heap: Arc<Mutex<Heap>>, work: mpsc::Receiver<Work>, reports: mpsc::Sender<Report>) {
    while let Ok(work) = work.recv() {
        // Every lock lives inside a command. No lock/borrow spans a receive or send.
        let report = match work {
            Work::Begin => {
                let mut heap = heap.lock().unwrap();
                let mut cap = begin(&mut heap);
                let request = heap.request(&mut cap, 1).unwrap();
                assert!(heap.resume(&mut cap, Ack(request)).is_err());
                assert!(heap.tick(&mut cap).is_err());
                assert!(heap.live);
                heap.validate(Some(&cap));
                Report::Parked(cap, request, thread::current().id())
            }
            Work::Reply(request, text) => {
                let mut heap = heap.lock().unwrap();
                match heap.reply(request, text) {
                    Ok(ack) => Report::Replied(ack),
                    Err(_) => Report::Rejected,
                }
            }
            Work::Continue(mut cap, ack, again) => {
                let mut heap = heap.lock().unwrap();
                heap.resume(&mut cap, ack).unwrap();
                assert!(heap.resume(&mut cap, ack).is_err());
                assert_eq!(heap.local_text(0), "owner-local");
                assert_eq!(heap.local_text(1), "peer-local");
                assert!(matches!(heap.cells[cap.argument], Some(Value::Strong)));
                assert!(heap.live);
                assert!(!heap.guest_return_ready(&cap));
                heap.validate(Some(&cap));
                if again {
                    assert_eq!(heap.text(1), "peer-update");
                    let second = heap.request(&mut cap, 1).unwrap();
                    assert_eq!(second.ticket, ack.0.ticket);
                    assert_eq!(second.pc, ack.0.pc);
                    assert_ne!(second.identity, ack.0.identity);
                    heap.validate(Some(&cap));
                    Report::Parked(cap, second, thread::current().id())
                } else {
                    assert_eq!(heap.text(1), "second-peer-update");
                    heap.tick(&mut cap).unwrap();
                    heap.validate(Some(&cap));
                    assert!(!heap.guest_return_ready(&cap));
                    heap.tick(&mut cap).unwrap();
                    heap.validate(Some(&cap));
                    assert!(heap.guest_return_ready(&cap));
                    assert!(!heap.live);
                    assert!(heap.cells[cap.argument].is_none());
                    assert!(heap.tick(&mut cap).is_err());
                    assert_eq!(heap.local_text(0), "owner-local");
                    assert_eq!(heap.local_text(1), "peer-local");
                    heap.leave(0);
                    heap.leave(1);
                    heap.validate(Some(&cap));
                    assert_eq!(heap.local_text(0), "base");
                    assert_eq!(heap.local_text(1), "base");
                    assert_eq!(heap.text(1), "second-peer-update");
                    Report::Finished(heap.events.clone(), thread::current().id())
                }
            }
            Work::StaleAck(mut cap, ack) => {
                let mut heap = heap.lock().unwrap();
                let events = heap.events.len();
                let pc = cap.pc;
                let mode = heap.mode;
                assert!(heap.resume(&mut cap, ack).is_err());
                assert_eq!(heap.events.len(), events);
                assert_eq!(cap.pc, pc);
                assert!(cap.paused);
                assert_eq!(heap.mode, mode);
                heap.validate(Some(&cap));
                Report::StaleRejected(cap)
            }
            Work::IdleProbe => Report::Idle,
            Work::Stop => break,
        };
        reports.send(report).unwrap();
    }
}

struct Outcome {
    events: Vec<String>,
    start: ThreadId,
    finish: ThreadId,
    first_handoff: Duration,
    peer_reply: Duration,
    completion: Duration,
}

fn receive(reports: &mpsc::Receiver<Report>) -> Report {
    // Timeout detects a broken experiment; scheduling uses explicit channels.
    reports
        .recv_timeout(Duration::from_secs(10))
        .expect("worker rendezvous stalled")
}

fn run() -> Outcome {
    let heap = Arc::new(Mutex::new(Heap::new()));
    let (report_sender, reports) = mpsc::channel();
    let mut workers = Vec::new();
    let mut queues = Vec::new();
    for _ in 0..2 {
        let (sender, receiver) = mpsc::channel();
        queues.push(sender);
        let heap = Arc::clone(&heap);
        let sender = report_sender.clone();
        workers.push(thread::spawn(move || worker(heap, receiver, sender)));
    }
    drop(report_sender);
    let started = Instant::now();
    queues[0].send(Work::Begin).unwrap();
    let Report::Parked(cap, first, start) = receive(&reports) else {
        panic!("expected first suspension")
    };
    let first_handoff = started.elapsed();
    queues[0].send(Work::IdleProbe).unwrap();
    assert!(matches!(receive(&reports), Report::Idle));
    let peer_started = Instant::now();
    queues[1].send(Work::Reply(first, "peer-update")).unwrap();
    let Report::Replied(first_ack) = receive(&reports) else {
        panic!("expected first reply")
    };
    let peer_reply = peer_started.elapsed();
    queues[1]
        .send(Work::Continue(cap, first_ack, true))
        .unwrap();
    let Report::Parked(cap, second, _) = receive(&reports) else {
        panic!("expected second suspension")
    };
    queues[1].send(Work::IdleProbe).unwrap();
    assert!(matches!(receive(&reports), Report::Idle));
    // Deliver the duplicate only after the second wait at the SAME ticket/PC.
    queues[0]
        .send(Work::Reply(first, "stale-first-update"))
        .unwrap();
    assert!(matches!(receive(&reports), Report::Rejected));
    {
        let heap = heap.lock().unwrap();
        assert_eq!(heap.mode, Mode::Waiting(second));
        assert_eq!(heap.text(1), "peer-update");
        assert!(heap.live);
        heap.validate(Some(&cap));
    }
    queues[0].send(Work::StaleAck(cap, first_ack)).unwrap();
    let Report::StaleRejected(cap) = receive(&reports) else {
        panic!("old acknowledgement consumed the new wait")
    };
    queues[0]
        .send(Work::Reply(second, "second-peer-update"))
        .unwrap();
    let Report::Replied(second_ack) = receive(&reports) else {
        panic!("expected second reply")
    };
    // Discriminating control: a valid second reply is now installed. An old
    // Ack must still fail; merely checking "some Answered at this PC" is wrong.
    queues[0].send(Work::StaleAck(cap, first_ack)).unwrap();
    let Report::StaleRejected(cap) = receive(&reports) else {
        panic!("old acknowledgement consumed the answered second wait")
    };
    {
        let heap = heap.lock().unwrap();
        assert_eq!(heap.mode, Mode::Answered(second));
        assert_eq!(heap.text(1), "second-peer-update");
        assert_eq!(cap.pc, second.pc);
        assert!(cap.paused);
        heap.validate(Some(&cap));
    }
    let completing = Instant::now();

    queues[1]
        .send(Work::Continue(cap, second_ack, false))
        .unwrap();
    let Report::Finished(events, finish) = receive(&reports) else {
        panic!("expected completed callback")
    };
    let completion = completing.elapsed();
    assert_ne!(start, finish);
    for queue in queues {
        queue.send(Work::Stop).unwrap();
    }
    for worker in workers {
        worker.join().unwrap();
    }
    Outcome {
        events,
        start,
        finish,
        first_handoff,
        peer_reply,
        completion,
    }
}

fn main() {
    let outcome = run();
    println!(
        "owner start={:?} finish={:?}; two workers, two waits, stale reply rejected",
        outcome.start, outcome.finish
    );
    println!(
        "sample_ns first_handoff={} peer_reply={} completion={}",
        outcome.first_handoff.as_nanos(),
        outcome.peer_reply.as_nanos(),
        outcome.completion.as_nanos()
    );
    println!("{}", outcome.events.join(" | "));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_two_worker_rendezvous_migrates_and_restores_without_replay() {
        let outcome = run();
        assert_ne!(outcome.start, outcome.finish);
        assert_eq!(
            outcome.events,
            [
                "D(c)",
                "instruction/0",
                "request/0/1/owner-local",
                "reply/0/peer-local",
                "resume/0/1/owner-local",
                "request/1/1/owner-local",
                "reply/1/peer-local",
                "resume/1/1/owner-local",
                "instruction/1",
                "instruction/2",
            ]
        );
    }

    #[test]
    fn old_ack_cannot_resume_a_new_answered_wait_at_same_pc() {
        let mut heap = Heap::new();
        let mut cap = begin(&mut heap);
        let first = heap.request(&mut cap, 1).unwrap();
        let first_ack = heap.reply(first, "peer-update").unwrap();
        heap.resume(&mut cap, first_ack).unwrap();
        let second = heap.request(&mut cap, 1).unwrap();
        assert_eq!((first.ticket, first.pc), (second.ticket, second.pc));
        let second_ack = heap.reply(second, "second-peer-update").unwrap();
        let event_count = heap.events.len();
        assert!(heap.resume(&mut cap, first_ack).is_err());
        assert_eq!(heap.mode, Mode::Answered(second));
        assert_eq!(heap.events.len(), event_count);
        assert_eq!(heap.text(1), "second-peer-update");
        assert_eq!(cap.pc, second.pc);
        assert!(cap.paused);
        heap.validate(Some(&cap));
        heap.resume(&mut cap, second_ack).unwrap();
        heap.validate(Some(&cap));
    }

    #[test]
    fn peer_cannot_overwrite_readonly_invocation_or_dispatch_another_death() {
        let mut heap = Heap::new();
        assert!(
            heap.write_plain(2, "cannot replace strong payload")
                .is_err()
        );
        let mut cap = begin(&mut heap);
        let events = heap.events.len();
        assert!(heap.request(&mut cap, 2).is_err());
        assert_eq!(heap.events.len(), events);
        assert_eq!(heap.mode, Mode::Running);
        assert_eq!(heap.selected, cap.owner);
        assert!(!cap.paused);
        assert_eq!(heap.next_request, 0);
        let request = heap.request(&mut cap, 1).unwrap();
        assert!(
            heap.write_plain(cap.argument, "cannot replace readonly scalar")
                .is_err()
        );
        assert_eq!(heap.mode, Mode::Waiting(request));
        assert!(matches!(heap.cells[cap.argument], Some(Value::Strong)));
        assert_eq!(heap.next_ticket, 1);
        heap.validate(Some(&cap));
    }
}
