# Retained-view native experiment

`formal/experiments/retained_views.rs` is an independent, single-worker Rust
experiment with ordinary scalar bindings. It measures selecting an already
retained continuation separately from accessing, changing and releasing its
state. It is not the paused ruperl compiler, a threaded runtime, a Perl source
executor or a proved refinement of the Lean model.

## Storage and ownership

A preassigned 64-bit canonical place ID indexes an immutable binary trie.
Each task retains its current root and a LIFO stack of saved bindings. Local
entry path-copies a fresh binding and saves the previous scalar, including
absence. Exit restores that one binding into the **current** tree. Unrelated
writes survive; no saved whole-tree snapshot is installed during unwind.
Task selection indexes the retained task vector and does not acquire or release
its root. Binding inheritance clones a root handle and starts an empty cleanup
stack; this is an experiment operation, not a proposed general Perl spawn rule.

Immutable nodes and scalar identities use `Rc`; the experiment deliberately
has no thread-safety or migration claim. A shared scalar has mutable COW string
backing (`RefCell<Arc<Vec<u8>>>`). Aliases to that scalar see the same writes;
a separate scalar value copy initially shares bytes and detaches on mutation.
Canonical-place interning, arrays, magic, object references, guest destructors,
weak-upgrade races and native parallel publication are outside this experiment.

A registry retains **weak** scalar observers only. True owners are trie leaves,
saved scalar bindings and escaped scalar aliases. There is no permanently
owning base, strong scalar registry or historical-root log. Host-node counts
measure support in the persistent DAG, not logical per-view holder multiplicity.
The checked correspondence concerns scalar presence versus weak upgradeability
at stable single-worker boundaries; it does not establish guest `DESTROY`
timing or logical refcount equality. Rust node/scalar drops execute no guest code.

Restoring equal bindings need not recover the original pointer sharing. An
unwind can retain a newly copied path alongside an equal path still held by a
peer. The experiment reports live/peak nodes and final reclamation rather than
assuming equal bindings imply equal node counts. This binary trie has high
constant-factor storage and mutation costs; it is a baseline, not a selected
production representation.

## Checks and reproduction

From the repository root:

```sh
rustc --edition=2024 -O -D warnings --test \
  formal/experiments/retained_views.rs -o /tmp/ruperl-retained-view-tests
/tmp/ruperl-retained-view-tests
rustc --edition=2024 -O -D warnings \
  formal/experiments/retained_views.rs -o /tmp/ruperl-retained-views
/tmp/ruperl-retained-views > /tmp/ruperl-retained-views.csv
/tmp/ruperl-retained-views --restoration-memory > /tmp/ruperl-restoration-memory.csv
```

Five tests cover:

- 6,000 deterministic randomized operations against an independent map/stack
  model, checking every effective binding, saved identity and scalar's weak
  upgradeability after each operation across all live tasks and escaped aliases;
- root alias acquisition without descendant cloning, nonfinal root release
  without descendant teardown, and complete final reclamation;
- independent task unwind, unrelated writes surviving restoration, a retained
  temporary expiring at its actual last holder, and shared scalar mutation;
- distinct scalar value copies sharing an 8-KiB buffer until a write detaches
  it, while aliases to one scalar continue to share mutation;
- exhaustive restoration retaining physically separate trees for equal binding
  maps, stabilizing on a second sweep and reclaiming them on task retirement.

## Measurements and limits

The sweep covers 54 configurations: 16/256/4096 bindings, 2/16/64 retained tasks,
0/8/64 pending locals, and clustered/dispersed place IDs. Precomputed dynamic
indices and per-iteration `black_box` prevent selection from collapsing to one
final assignment. Selection reports minimum/median/maximum of seven samples of
200,000 operations. Every configuration asserts zero changes to node visits,
allocations, releases, live/peak counts and copied bytes during selection.

Switch-plus-lookup, single-task lookup, nonfinal root alias acquire/release,
local entry, restoration and final pool drop are separate columns. An untimed
entry/exit pair reports node visits/allocations/releases and copied bytes.
Local timing excludes fresh scalar construction; it includes node allocation,
root replacement and resulting reclamation. Entry/exit samples use per-operation
clocks and are especially sensitive to timing overhead. Lookup and mutation
retain thread-local instrumentation overhead. Final drop includes saved bindings
and all retained roots; it is not hidden in the selector timing. Every case ends
with zero live nodes and equal cumulative allocation/release counts.

These are local microbenchmarks on a live machine, without affinity or frequency
control. The selector timing includes indexing and benchmark overhead; it is
not a Perl scheduler latency measurement. The instrumentation shows which work
is absent from selection. Namespace size and pending cleanup instead affect
lookup, edit, retained memory and reclamation. General callback integration,
structural-array fidelity, formal backend simulation and parallel memory
protocols remain separate obligations.

## Recorded results and retained-memory cost

The local 2026-11-30 run is recorded in
`formal/evidence/retained-views-2026-11-30.csv`, with compiler/CPU/source digest
in the adjacent `.txt` record. Selector medians range from 1.280 to 1.482 ns;
the stronger observation is zero instrumented trie operations in every case.
This number measures selection of an existing descriptor/address, without
scheduler state save, resume, polling or work stealing. The root-alias column
includes both acquisition and nonfinal drop. Only selector timing has seven
samples; other timing columns are averages of one loop or one final drop.
Trie counters do not count every machine load, host reference increment or
allocator byte. Pending local depth varies; trie depth is always 64.

The separate memory sweep retains an original peer and then localizes/restores
every key in each other task. All frames are empty and every restored scalar
is pointer-identical to the peer's scalar. Nevertheless, each touched task now
owns a physically separate node tree. In all 18 configurations, live nodes rise
from one tree to `roots × original_nodes`, stay at that count after a second
sweep, fall back to the original peer's tree when other tasks retire, and reach
zero after the peer retires. For 4096 dispersed keys and 8 tasks this is
220745 → 1765960 → 1765960 → 220745 → 0 nodes. Scalar payloads remain shared.

This is a storage warning about the simple full-binding trie. It neither
invalidates cheap selection nor proves that another representation can recover
sharing safely. Deduplication, inherited overrides, compact deltas or selective
path reuse need their own identity/lifetime contracts; restoring a stale entire
root would lose unrelated writes and is not an acceptable shortcut.
