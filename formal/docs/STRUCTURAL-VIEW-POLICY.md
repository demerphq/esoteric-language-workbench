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
