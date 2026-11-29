# Mixed cell identities and frame-owned destruction

`MixedLifetime` joins hash-entry localization, array-element localization and
writable escaped cells in one scalar-cell table, one holder table, one target
counter, one generation registry and one authoritative per-task tagged stack.
It removes the permanent ARRAY pins used by the earlier MixedOwners executor.
The containing lexical HASH remains explicitly retained.

The decisive execution has no independent strong array copy. An outer scope
localizes `$hash{bar}[2]`; an inner scope localizes `$hash{bar}` to text. An
escaped reference to the original hash-entry cell writes `changed` into that
old cell, removing its array reference. The array frame is then its only owner.

## Ownership and identity

All parent cells, fresh hash-entry cells and array-element cells occupy the
same stable-ID table. Hash localization moves the current cell holder into a
saved frame and allocates a new cell for the temporary. It does not copy the
saved payload or add another owner of that payload's referent.

An array frame saves the actual target handle, signed selector and old element
cell. It adds one target owner. Entry resolves the current hash binding and
reads its actual strong array value; exit uses the captured target rather than
rewalking a parent that may now contain text. Ordinary escaped-cell writes load
the actual old payload, acquire incoming ownership, publish the new payload and
release the old owner.

The canonical array inventory contributes its child holders once. An active
private array view contributes its selected children once; saved frames and
escaped captures contribute their own cell-holder occurrences. A cell's strong
payload owns its referent once while occupied, independently of holder count.
Native operations maintain counters; root and object inventories are proof
projections, not owner scans on release or task selection.

The runtime stack contains tagged hash and array frames only. The array-only
projection preserves their order and its length equals actual array-frame
owner multiplicity. A hash pop leaves that projection unchanged. The cached
array depth is checked against that inventory.

## Both actual pops

Before cleanup the current parent reads `inner`, its old escaped cell reads
`changed`, and the weak observer reads the array's `outer` temporary. The
maintained target count is exactly one: the pending array frame. The hash
frame holds the saved cell, whose actual contents no longer own the array.

The first actual pop restores the old cell identity, making the parent read
`changed`. It removes the inner temporary cell, retains the array frame and
keeps weak observation of `outer` live. The complete holder/cache/occupancy and
object/view/depth invariants are checked at this intermediate state.

The second pop restores the captured array element, then releases the displaced
temporary cell. Its target decrement is still pending: the selected private
view contains the actual restored cell, the object counter is one, and the
post-pop ownership inventory is zero. `releaseValue` observes that restored
selection before either its private view or children are detached. The
canonical inventory then retires, followed by the private inventory; captured
cell holders survive as required.

`final_release_observes_actual_selected_restoration` proves the native event
uses the actual selected view under a last-owner counter and successful
execution. It does not rely on a canonical fallback coincidentally containing
`old`. The pre-release and post-observation witnesses explicitly retain the
restored private selection and old child until observation has completed.

The final parent remains `changed`, the stack is empty, weak identity is dead,
and the event is exactly D(old). All array and temporary cells are detached;
the changed parent cell remains held by the lexical binding and escaped alias.

## Independent evidence and proof frontier

Probe 149 independently executes the ordinary Perl program and prints:

```
in=inner/changed/outer middle=changed/outer D(old) after=changed/gone
```

Its stored weak handle is seeded from an actual parent read. The model checks
that handle's full identity and current registry entry. It renders actual
payload/view reads and every completed event interval. It does not seed a
strong copy that could conceal missing frame ownership.

Lean checks success of both actual pops, the complete initial/before-cleanup/
after-each-pop invariants, pending final-release counts, and the native selected
observation law. The table certificate covers every Nat location, not just a
sample prefix. Selector switching changes only the selector.

A universal invariant-preservation theorem for every MixedLifetime command is
still an obligation. Earlier finite-schedule theorems for the shared and
writable parent executors remain intact; they are not silently promoted to this
new joined executor. Initial cache construction is not validation of arbitrary
input heaps. The public Valid predicate includes the admitted strong-target
and nonstrong-child domain.

## Limits that constrain the next design step

This joins one present hash entry to one tracked array with nonstrong children.
It does not yet join containing-hash teardown, distinct replacement objects,
object-valued children, arbitrary mixed paths, sparse arrays or callbacks.
Array structural edits are not admitted here. The private view retires when
its last array frame exits, which is only justified for this fixed-shape slice.

For broader source behavior, neither disposable private snapshots nor an owning
stale canonical snapshot is acceptable. A push during local must survive scope
exit, and void removal of the last blessed child must destroy it immediately.
Use an authoritative structural-edit model plus explicit localization records;
define peer visibility/rebase policy and task/object association lifetime before
generalizing ownership. WORKPLAN records this integration obligation.

Commands are atomic specification transitions. Cell/list allocation, indexed
lookup, counter keys and detachment have separate costs. A cheap selector switch
does not prove native thread safety or cheap admission/whole-object destruction.

The parent-only writer has an explicit proof-domain capability separation:
current/saved hash-entry cells and writable captures cannot overlap canonical,
private or saved array-child cells. Without it, an admitted child capture could
store a strong array reference and violate the nonstrong-child domain. The
counterexample is recorded and rejected by Valid. This premise adds no runtime
child census. A future general child-object kernel must replace this bounded
domain rather than imposing it on the Perl language.

## Universal preservation progress

MixedLifetimePreservation now proves all Valid fields for observer setup,
selector switching, parent capture and hash-entry localization, for arbitrary
admitted states and task counts. This includes the new role separation, not
just numerical cache balance. Hash entry adds only the new payload owner;
transferring its old binding cell into the frame adds no referent owner.

The proof derives native fresh allocation and counter updates from actual
successful operations. It proves that the new parent capability is either an
old parent capability or the freshly allocated cell, which cannot be an old
child because that child was occupied. No runtime capability census is added.
Array entry and cleanup now complete universal preservation for successful
operations in the joined command set.

## Checked pending-release phases

CellArenaLaws factors occupancy under the actual generic holder kernel. It
proves total release for a positive coherent count, preservation of every
surviving payload, and that only the actual value returned by final cell
detachment removes a referent owner. The counter delta is checked at every
key. It does not dispatch object finalizers or invent an extra strong copy.

MixedLifetimeRelease composes these laws with canonical and private inventory
cleanup. Every occurrence is charged, including duplicate positions. Batch
release is total for the stated positive pending inventory of plain cells.
A remaining global owner prevents destruction and preserves heap/view state.
A final pending decrement restores the five-field ownership Boundary: exact
cell counts, occupancy, exact object count, liveness and canonical presence.
Retiring the selected restored inventory afterward restores that Boundary too.

The actual final pop in 149 now instantiates both generic phase theorems. They
cover intermediate atomic cleanup states whose counter still accounts for a
just-popped frame or whose private selection still awaits detachment. Boundary
is deliberately weaker than public Valid: frame alignment, target tags, scalar
domain and role separation remain obligations of the enclosing scope proof.
Both cleanup variants now supply all remaining public Valid fields. General callbacks and resurrection
remain outside this release kernel.

## Generic parent writes and hash cleanup

MixedLifetimeScopes proves full Valid preservation for every successful hash
pop. MixedLifetimeWrites proves it for actual captured-parent assignment,
including acquire-before-publication and release of the loaded old value.
Both compose the generic pending-debt Boundary with erasure, retained payloads
and parent/child capability separation; neither scans the roots at runtime.
These laws hold at arbitrary finite task count, rather than only for 149.

Probe 150 adds entry through a live weak parent. Resolution checks the actual
loaded handle, generation and current registry before acquiring the array
frame owner. The separate source scalar has two cell holders but contributes
only one object owner. Overwriting it leaves only the frame; the final exit
observes the restored element and expires both actual weak observations.
A live handle from another generation cannot supply the tracked target.
Raw weak assignment operands remain outside this bounded write API; this
resolution does not prove a native concurrent weak-upgrade protocol.

## Complete successful-schedule preservation

MixedLifetimeArrayEntry joins source-view attachment, fresh text allocation
and the frame's one target owner. The displaced cell moves into saved state;
duplicate positions retain their actual holder multiplicity. Fresh allocation
cannot overlap an old parent capability. Live weak resolution contributes no
independent persistent value owner.

MixedLifetimeArrayExit restores the saved cell before dropping the displaced
cell and frame owner. Its intermediate Boundary permits a restored private
view at depth zero until final observation and inventory retirement complete.
The full Valid invariant holds afterward, both when peers retain the array
and when this release destroys it.

MixedLifetimeSchedules supplies seven actual commands and their finite fold.
Every successful command, every successful finite schedule from Valid, and
every successful prefix of a completed schedule preserve all eleven fields.
Both 149 and 150 now instantiate that generic law. The checked schedules admit
arbitrary finite task counts and explicit selection changes; they do not prove
native concurrent atomicity.

Successful schedules have an explicit success premise. A malformed pending
selector can satisfy Valid and still be unsupported by leave. The separate
reachable-selector and total-unwind layer below discharges this gap for the
present fixed-shape executor. Fixed lengths, plain children, one tracked array and a
retained containing hash remain the bounded domain. Structural edits, general
objects, effectful callbacks and source elaboration remain open.

## Reachable selectors and complete unwind

MixedLifetimeSelectors retains the actual resolveIndex equation from entry.
Its separate Safe predicate says every pending array frame resolves against
its task's current private shape. Every successful admitted command preserves
Safe alongside Valid. Array replacement keeps length; hash cleanup and parent
writes cannot change selectors or their private shape. Retirement at depth
zero cannot discard the view of an older array frame.

MixedLifetimeTotality proves that every nonempty Valid+Safe selected stack can
pop. Positive holder counts make actual detachment total; canonical and private
inventories remain occupied and plain, including duplicate positions. Pending
target release therefore completes whether it is the last global owner or not.
Each pop keeps the selected task and decreases its pending length by exactly
one. Induction then proves complete finite unwind, preserving Valid and Safe.

The composed theorem starts with empty stacks and a valid shared heap, runs
any successful admitted program, then guarantees that its selected task can
unwind completely. An explicit malformed index-9 construction satisfies Valid
but violates Safe and cannot pop; the extra premise is necessary.

These are fixed-shape language/provider guarantees, not a proof that arbitrary
Perl source elaborates successfully. Structural shrinking can require array
extension or different restoration behavior and needs a new provider contract.
