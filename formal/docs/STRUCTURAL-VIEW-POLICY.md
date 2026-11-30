# Structural view policy experiment: SV1

SV1 is a versioned design experiment extending the explicit view-admission
proposal in VIEW-ADMISSION. It is not a user decision about default cross-task
Perl semantics. Ordinary Perl has no built-in oracle for two such task views.
Same-task operations must still preserve the independently observed language
behavior, including shifted temporaries and restoration against current shape.

## Admission and visibility

Two explicitly admitted tasks retain separate authoritative current sequences
for the same outer ARRAY A. Admission from an authorized unlocalized donor
initially shares the scalar identities. Reading an object reference alone does
not create a new view. Yielding and resuming one task retains that task's
existing sequence, saved frames and cleanup queue.

| Operation | SV1 visibility |
|---|---|
| Alias dereference within one task | Uses that task's current view of A |
| Shift, pop, push, insertion or replacement of positions | Changes the selected task's structure |
| Write through an already shared scalar identity | Visible to every view/frame/alias retaining that scalar |
| Scope exit | Restores the saved selector against the current shape of the same task |
| Switch between retained tasks | Changes selection; does not replay frames, merge views or copy payloads |

This choice affects ordinary structural edits even when no `local` is active.
A separate no-local control must expose that fact. An explicitly shared-
structure domain would need a different contract for a peer shifting/deleting
positions while another task has them localized. SV1 does not supply that
contract or select a production default.

A task's current sequence persists after its final local frame is popped.
Returning to a stale fallback could discard ordinary edits or a temporary that
moved to a surviving position. A real peer view may retain old scalars; an
unobservable owning canonical shadow must not pin them. The outer A itself is
retained by explicit strong aliases in both tasks for this experiment. General
association admission/retirement and object-A destruction remain separate.

## Decisive interleaving

Use actual scalar identities `a=1`, `b=2`, `c=3`, and allocate `t` freshly.
Let scalar c hold the one tracked child object C, whose own label is stored
separately from A. No strong test observer retains c or C.

| Step | Task 0 structure | Task 1 structure | Required observation |
|---|---|---|---|
| Explicit admission | `[a,b,c]` | `[a,b,c]` | Both views retain the same scalar IDs |
| Task 0 localizes index 1 | `[a,t,c]`, saved b | `[a,b,c]` | Saved b is a holder, not a copied value |
| Task 1 shifts | `[a,t,c]`, saved b | `[b,c]` | Task 0's shape/frame/queue is unchanged |
| Task 1 writes position 0 | `[a,t,c]`, saved b | `[b,c]` | The shared scalar b now contains `B+` |
| Task 0 resumes | `[a,t,c]`, saved b | `[b,c]` | Actual saved b reads `B+` |
| Task 0 shifts and restores index 1 | `[t,b]`, no frame | `[b,c]` | t survives; restored b still reads `B+` |
| Task 0 drains displaced c | `[t,b]` | `[b,c]` | c remains occupied; C has no destructor event yet |
| Task 1 removes c | `[t,b]` | `[b]` | Actual last scalar holder detaches c and starts C's finalizer |

Two positional holders of scalar c do not create two stored strong payloads.
The global object owner count includes its occupied scalar once. C's weak
identity stays live during its real finalizer and retires afterward. Its callback
must run under the actual final releasing task. Check task 1 in the callback
ticket/caller identity itself; relabeling an outer view around a fixed-task
runtime would not establish this property. No stale task-0 heap snapshot may
replace task 1's write or counters.

Also test two unlocalized admitted views: task 1 pushes a new scalar and task 0
keeps its old structure; writing shared b remains visible to task 0. This
separates the structural policy from the meaning of localization itself.

## Proof and implementation gates

The experiment must use one current shared runtime and frontier. Focusing a
selected structural context must pass that runtime into the actual operations;
committing an operation keeps its returned runtime and changes only the selected
context. Do not run a peer command against a separately retained heap copy.

Pure selection should preserve all cells, counters, registry, event history,
contexts, frames and queues. Generic command framing must preserve every
unselected structure. Ownership counts must derive from both actual context
inventories plus native runtime roots; each occupied scalar's referent payload
is counted once. Bootstrap/root sums may enumerate these projections. Ordinary
mutation and release paths must keep using point-maintained counters.

Initial scope is one retained A, two admitted views, one tracked C and a finite
interleaving. Switches occur at guest-quiescent cuts: the current release queue
is empty and no callback is active, although a `local` frame may remain saved.
The runtime still has one active ticket/argument/unwind record, so peer execution
during a suspended finalizer needs additional owner-tagged cleanup and resume
protocols. It is outside this first witness.

The existing structural operations now accept a runtime task count, retaining
one-task defaults and the existing one-task proof scope. The experiment can
therefore use a real two-task runtime and inspect the finalizer ticket's caller.
This signature generalization alone does not lift the one-task invariants to
multiple structural contexts.

Native parallel publication, weak-upgrade races, arbitrary guest
callbacks, multiple simultaneously active object finalizers and mutable graph
message transfer remain outside that scope. The result is a design-policy
witness and refinement target, not a threaded interpreter or a general
multi-task structural semantics.

## Checked SV1 execution

`TaskStructuralViews`, `TaskStructuralViewLaws` and
`TaskStructuralViewExamples` now execute this witness with an actual two-task
runtime. Focusing passes the current shared runtime to the existing structural
operations; committing retains their entire returned runtime and changes only
the input-selected context. Generic laws preserve every unselected context and
all runtime fields on a pure selector switch. Text allocation and plain scalar
write publication preserve ownership counted from both actual context root
inventories. Peer and selected roots may contain the same scalar identity.

The execution follows the table above. Task 1 writes `B+` through its current
position; task 0 reads that value through its actual saved restoration cell.
The moved temporary survives restoration. The peer's remaining holder prevents
early child destruction; its later pop enters a real callback whose ticket,
cursor and selected runtime all identify task 1. The actual callback prefix
drives to the same completed state as the combined pop-and-drain operation.
Stored weak observers distinguish scalar detachment, live object finalization
and final retirement. A separate unlocalized control demonstrates private
structure with shared scalar writes.

Sixteen concrete checkpoints have exact all-cell holder counts, scalar
occupancy and object ownership. These are execution certificates, not a general
pool cleanup invariant. Bootstrap admits two externally retained A views;
reference-driven admission and A's own lifetime are not implemented here.
The selector guard checks the current release queue; empty peer queues follow
from this reachable execution protocol, not from arbitrary pool construction.
Functional context maps and list shapes carry no native access-time bound.

Next lift the existing focused cleanup invariant over a fixed proof-only
prefix of actual peer-root occurrences. Keep the single-task specialization,
avoid a second mutable ownership ledger, and prove the releasing task remains
selected through the bounded drain before recomposing a general pool boundary.

## Protected pool cleanup

That cleanup lift is now checked. The existing Ready/Running invariant,
successful default steps and schedules, and total bounded drain accept any
finite runtime task count and a fixed ambient structural-root prefix. Their
empty-prefix defaults preserve the previous single-task examples. The prefix
contains holder occurrences, so it may repeat or overlap selected roots.
Native runtime roots already include every native task's holdings and are
not added a second time.

`StructuralArrayTaskFraming` derives a footprint from actual release,
registration, body, return and driver operations: the releasing task stays
selected, the arena does not shrink, and no new child capabilities appear.
The footprint preserves a peer's layout and allocated weak-observer bounds
without asserting its read results stay unchanged. Shared scalar mutation and
weak retirement can change those observations.

`TaskStructuralCleanup` focuses the selected context with roots projected from
the actual other context. Its ReadyPool boundary requires a full focused Ready,
both layouts and empty peer queues. The actual protected drain is total from
that boundary and returns full ReadyPool, exact global ownership, an empty
selected queue, the same selected task and identical peer contexts. It reuses
the existing driver and commits its entire current shared runtime. No release
operation enumerates the proof prefix or native root inventory.

ReadyPool is a storage/phase boundary: each layout preserves its captured A
identity, but it does not assert that both contexts name `cfg.outer`. The SV1
bootstrap and concrete witness admit that same-object relationship explicitly.

Two initial-heap controls derive their endpoint readiness through that generic
theorem. A peer alias of the same scalar prevents scalar detachment. A peer's
different scalar containing the same strong object permits detachment of the
outgoing scalar but prevents object finalization; its weak scalar observer
expires while the object weak reference stays live. These are separate ownership
effects, both handled by the maintained counters.

The interval is protected: peer operations do not run during this drain. The
runtime still has one active ticket and one invocation/argument record. Arbitrary
guest callbacks need not terminate. Guest publication into this multi-task
boundary and switch/readiness composition remain next obligations; the current
totality theorem starts from an admitted ReadyPool rather than assuming its
endpoint. Outer-A lifetime, general graph teardown and native synchronization
remain separate.

## Composed guest interleavings

Guest publication and quiescent switching now establish that boundary.
`TaskStructuralPublication` reuses the generalized focused publication proofs
for localization, shift, restoration, pop, push and observation, and adds the
actual guarded plain-scalar write. Its footprint preserves selected identity,
arena bounds and peer roles. A successful actual publication has total protected
cleanup returning full ReadyPool and ownership, with every peer context intact.
The lower storage lemma for plain text assignment does not grant arbitrary
source write permission: the real operation still loads its current slot,
checks the actual payload and enforces readonly status.

Quiescent selection is total from ReadyPool plus an empty selected queue. The
peerQuiet field supplies empty destination queues; proof re-projection moves
the new peer's actual occurrences into the ambient prefix. Selection preserves
full readiness and ownership without changing stored contexts or replaying
locals. No assumption that both objects equal `cfg.outer` is introduced.

`TaskStructuralProgram` executes finite guest/select lists. Dynamic admission
checks only actual guest publication support at successive states; it assumes
neither cleanup success nor endpoint validity. From one quiescent ReadyPool,
every admitted finite interleaving is total and returns quiescent ReadyPool with
exact ownership. Switch success follows from that invariant, not an admission
premise. Commands remain the bounded SV1 API, not a textual Perl parser.

The ten-action original SV1 witness now derives its final ReadyPool through
this theorem from one admitted initial heap. It includes shared saved-cell
mutation, moved temporary survival and task-1 final release. The older closed
checkpoints still expose individual observations but are no longer needed as
intermediate readiness assumptions for the composed program. Cleanup runs in
a protected interval; parallel independent callbacks remain outside this model.
