# One shared parent cell, multiple task views

`SharedParentView` joins a real shared scalar's stored strong reference to the
existing task-view lifetime model. Two tasks can retain aliases to the same
scalar cell without inventing two strong references to its array. Copying the
stored array reference creates a separate owner. Releasing the final cell
holder removes the stored owner and may immediately destroy the array.

The new ordinary Perl comparison also checks a necessary access rule: loading
an array reference through a parent-cell alias supplies object identity;
dereferencing that identity uses the calling task's current view. A `local`
temporary established through an independent copy is visible through aliases
to the parent scalar in that same task.

## Bounded representation

The underlying ViewLifetime indices are owner contexts. Context zero represents
one shared scalar cell's occupied strong-value slot and its source array view.
Positive contexts represent real user tasks. `payload` loads the actual slot
from context zero's value storage; there is no second cached value field or
extra strong reference attached to a reader alias.

The parent cell's holder registers form a list, tagged by the real task owning
each register. There is one stable implicit cell identity. `authorized` loads
an actual register and checks its owning task. `shareAlias` is an explicit
authorized transfer of a cell handle; it adds a holder, without copying the
array value. `dropAliasAt` loads and removes an actual selected register in
its owning task, independently of peer release order. Its decomposition theorem
preserves all other registers in their original order. `dropAlias` is the
index-zero shorthand. These are current list indices, not stable register IDs;
sharing and release can shift them. General allocation/reuse is not modeled.

The source context has no local frames or captured element references. Its
stored values are exactly one strong target reference while any cell holders
remain, and empty after final cell detachment. Its selected shape consequently
exists exactly while that scalar owns its array reference. Public task
commands cannot select or mutate the source context's structural state.

The source view contributes a real child-holder inventory. It is not free
metadata. This one-cell construction does not establish that every scalar
reference in an arbitrary graph should carry a separate complete source view;
shared view-node ownership needs its own refinement.

## Reads and copies

An authorized `read` loads the actual parent value, validates its full target
handle and shared liveness, then reads through the **calling task's** view.
It does not read through the source view instead of the caller's locals.
An inactive task has no dereference view: this API returns an unsupported
result until explicit copying/admission. This is a model boundary, not a
promised Perl exception or full source-access elaboration.

The loaded identity is an uncounted borrow only within this atomic read/copy.
It cannot escape, yield or cross a callback. Escaping or suspended access must
publish a genuine strong occurrence or establish a separate borrow lifetime.

`copy` first validates that same actual alias and stored value. For an inactive
task it invokes checked fresh admission using the cell's unlocalized source
view. For an active task it acquires one independent value while preserving
the current view, frames and captured cells, including a frame-only view with
no existing value register. Both cases add one object owner. Only first
admission attaches a new positional child inventory.

The reusable active acquisition helper is factored from weak upgrade; parent
copy does not fabricate a weak observer to obtain ownership. Cross-task alias
sharing remains an authorized input, not a proved mailbox permission protocol.

## Release and destruction

Dropping a nonfinal scalar alias decrements its cell-holder count and changes
no array ownership or view state. Dropping the final alias releases the
source context's one actual strong value through ViewLifetime.dropValue. That
operation empties the value slot and retires the source view. If a real task
still owns the array, its view and retained children survive without an array
destructor. If no owner remains, the array is destroyed immediately and weak
identity expires.

Final release by a real task observes that task's restored view. Final release
by the shared cell observes its source view. This distinguishes the view used
for the destructor's modeled own-element read from the real task executing the
release. The wrapper restores the real caller's selector before returning.
This is a proposed async finalization policy. It does not prove ambient `local`
lookup, arbitrary callback effects, resurrection or exception handling inside
real destructor code.

## Checked results and controls

`parent_cell_contributes_once` separates the maintained target count into
zero-or-one occupied parent value plus real tasks' strong values and local
frames. Cell-holder multiplicity never appears as target multiplicity.
`finite_schedules_preserve_cell_and_view_ownership` composes alias sharing,
actual parent copies, final/nonfinal cell release and every existing bounded
task-view command. It preserves holder counts, source occupancy, target counts,
cell coverage, liveness and the real caller selector.

`ViewFraming` proves that successful commands preserve every unselected owner
context. This derives protection of the source from the operational commands,
without comparing whole source shapes after each runtime operation.

Executable constructions distinguish the important cases:

- Two cell readers start with one array owner and no admitted user-task views.
  Another cell alias adds no target owner; an actual copied value adds one.
- A task's parent-cell dereference sees its `local` temporary; the source view
  still selects the old cell. An inactive peer cannot silently borrow that view.
- An active frame-only task copies the parent value without replacing its local.
- Removing the parent cell first leaves a task-private `private` value live;
  the final real-task drop observes `D(private)`. Reversing release order makes
  the parent cell last and observes `D(old)`, with the real caller restored.
- A frame can remain the final owner after the shared parent cell disappears;
  its exit restores `old` before final destruction.

Both contrasting release schedules actually succeed from a proved-valid initial
state and satisfy the full wrapper invariant. A further schedule releases B's
nonhead register while A's earlier register remains live. B's release preserves
the entire array state; A's final release then emits exactly one D(old). Foreign
and missing register releases are rejected.

Probe 147 separately checks the sequential language contract. A helper returns
an alias to a lexical scalar, so no hidden lexical holder keeps that scalar
alive. Two aliases share the scalar; an independent array-reference copy
localizes an element. All three dereference paths see `temp`, then restore
`old`. Dropping one scalar alias and then the independent copy leaves the array
alive; dropping the final scalar alias destroys it and clears its weak ref.
The model renders event deltas for every interval and matches the independent
Perl observation. The divergent-task finalizer cases have no ordinary Perl
async oracle and remain explicit extension policies.

## Remaining integration and costs

The parent scalar always contains this one strong array reference until it is
detached. Writable replacement, weak/plain stored values, hash membership and
parent-hash destruction are not lifted from the earlier CapturedWrites model.
The source shape is fixed; task locals and structural rebindings can vary.
Text children, one target, bounded dense shapes and array-only frame stacks
remain the domain. Object-valued children and the mixed tagged hash/array stack
still need composition with this dynamic ownership layer.

Owner-context indices are a specification/reuse technique, not a proposal to
allocate a full scheduler task for every scalar. Native representations need
efficient distinct cell, task and view records. Alias lookup is list-based;
source admission attaches actual shape occurrences; retirement releases them.
Maintained object/cell counts need no owner census, but list lookup and indexed
removal can traverse the holder prefix, possibly the entire alias list. This is
not a constant-time holder-register representation. No constant-time admission,
native map, whole-operation reclamation or thread synchronization is proved. Commands remain atomic, with no native
weak-upgrade or concurrent last-owner protocol.

The successor WritableParentView now composes this strong case with occupied
plain cells, overwrite, actual-copy reinstallation and same-cell assignment.
See WRITABLE-PARENT-VIEW for the finite writable action set and probe 148;
different replacement objects, parent-hash teardown and mixed frames remain open.
