# Allocation safety across suspended tasks

`UnifiedPool` composes the ordinary hash/array cleanup state with a shared
cell heap and one allocation frontier. A task stores only its hash view, array
view, captured scalar references, tagged pending stack, restored audit trace,
exit reason and blocked flag. The old auxiliary hash stack is not stored;
constructing a task snapshot supplies an empty legacy stack.

The shared state contains the cell heap, monotone `next`, fixed base array
shapes, task map and selected task ID. Selecting a task changes only that ID.
Dispatch projects the selected task with the shared heap/frontier, executes
one abstract atomic command and stores its resulting private payload. Shared
heap writes and frontier increments are published once, rather than restoring
an old task's copy of either on resume.

## What the global theorem establishes

`arbitrary_interleaving_preserves_all_task_roots` covers any finite schedule
of the modeled commands: hash and in-range array entry, existing-cell capture,
captured writes, fresh array push/unshift, array clear, reason changes and one
unwind step. Well-formedness holds for every task after every such schedule.

The enumerated scalar root classes are:

- Base hash entries and raw task hash overrides.
- Base array shapes and raw task array-shape overrides.
- Cells retained by either kind of pending cleanup frame.
- Captured scalar references.

Every such root lies below the shared frontier. It cannot alias the next fresh
cell. The bound also covers unselected tasks, shapes not currently selected
through a source path, and saved cells removed from their arrays. Historical
cell IDs in the audit trace are observations, not dereferenced program roots.
Aggregate object references have a distinct identity role; this is not a full
arbitrary-Perl reachable-heap/GC invariant.

Freshness is more than preserving types or well-formedness. Separate theorems
show that allocating a hash temporary, array temporary or new push/unshift
cell preserves the **contents of every cell below the old frontier**. Combining
that fact with the global root bound rules out clobbering a suspended peer's
live data. Intentional writes through captured references are excluded from
this value-preservation claim: their purpose is to change existing cells.

The operation definition does not scan peers' roots. The proof quantifies over
all tasks to establish the maintained invariant; it does not add a runtime
loop over them. Allocation uses the shared frontier and a single cell update.

## The frame-only witness

`UnifiedPoolExamples` starts with empty fixed array bases. Task B pushes a
fresh cell 1 into its private shape, then localizes that position using cell 2.
Cell 1 is no longer present in any current shape. A checked universal property
shows that it is absent from every base, raw hash view, raw array view and
captured list in every task. B's saved array frame retains it.

Task A then allocates cells 3, 4 and 5 for hash/array work and unwinds. B's
saved cell 1 still contains `saved`. B restores it and can retain references
to both it and the temporary cell 2. This tests a genuinely frame-only root;
a cell drawn from a fixed base array would have remained rooted there too.

A separate branch lets B's older localization unwind while A's two newer
scopes remain active. Each task reads its own cell for the same logical array
identity. Another example deliberately captures the same base scalar in two
tasks and writes it from one; the other sees that shared-cell write. Structural
view isolation and value isolation are therefore distinguished explicitly.

These are Lean-checked candidate async behaviors, not observations of built-in
Perl async operations. The existing 29 sequential Perl probes and nineteen
model comparisons are unchanged by this increment.

## Unsupported operations stay local

Array entry/capture preconditions are evaluated before allocation. If a case
is outside the dense/in-range model, dispatch sets only that task's blocked
flag. Its shared heap, frontier, pending stack and completed trace are retained.
A failed entry does not create a cleanup frame. An unsupported unwind retains
the failed frame, as established in UNWIND.

All later pool commands for a blocked task are absorbed. Other tasks remain
runnable and can allocate or mutate shared cells, so the blocked task's next
snapshot can still see a changed shared heap/frontier. This is a modeling boundary, not a claim that Perl
would throw or stop on those cases. Capturing an absent hash entry still uses
the existing low-level no-op convention; reference-taking autovivification
is not included in this command set.
An out-of-range captured-reference slot is also a bounded no-op primitive,
not an invalid-array command that sets the blocked flag. These distinctions
do not specify source-level Perl diagnostics.

## Policies and remaining work

Array shape changes and dynamic entry bindings are task-private views of the
same logical object identities. Scalar-cell contents are intentionally shared
when references select the same cell. These are explicit candidate extension
rules; Perl's sequential observations do not specify winners for competing
async structural writes. Fork/spawn inheritance, sharing/merge protocols and
external singleton behavior still need contracts. Bases and canonical encoding
remain fixed during the checked schedules.

The commands are abstract atomic steps. The proofs do not implement a parallel
allocator, prove lock-free behavior or model interruption inside allocation.
The natural-ID frontier never wraps or reuses an ID. Finite handles, reclamation,
object allocation and arbitrary reachability require additional invariants.
Task/cell maps are function-valued specifications, so native lookup/dispatch
latency is not inferred from this result. The shape provider retains its dense
list traversal and explicit-override retention limits.

This closes the ordinary shared-pool root-composition gap. EffectfulUnwind now
checks a prepared ordinary/callback stack; its active code/request/backend
roots are not yet integrated into this pool invariant. Neither result proves
all Perl operations and source paths use these providers correctly.

CALLBACK-ROOTS extends the study to effectful cleanup tasks with explicit
backend/request/code descriptors. Its first-order return environment retains a
cell after every ordinary binding and saved frame has stopped naming it. Peer
allocation and actual resume preserve that cell and the advanced shared heap.
The general reentrant callback interpreter still needs a complete descriptor
and an instantiation of the provider contract.
