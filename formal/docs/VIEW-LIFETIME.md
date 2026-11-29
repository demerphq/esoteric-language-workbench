# Shared cells, task views and array lifetime

`ViewLifetime` joins task-relative array bindings to one shared cell arena,
one maintained cell-holder table, one array-owner counter and one weak registry.
It does not clone the array heap or registry for each task. A view is retained
while that task has an explicit incoming array value or a pending local frame.
Selecting a task changes only the selector; it does not replay localizations,
attach child holders or retire the previous task's view.

This is a bounded shared-view construction with a proposed async policy. It
is not an end-to-end lift of the writable hash/bar pipeline into a complete
Perl object graph. The earlier parent/cell/value results and this view layer
still need that composition.

## Owners and child holders are separate inventories

Each admitted task has:

```
optional current shape + saved local frames + strong incoming values
+ captured scalar-cell IDs
```

Incoming values are actual strong references to the one admitted array. Their
multiplicity plus the number of pending target frames determines that task's
array-owner count. The global count is the sum of those real occurrences.
A checked bridge relates incoming-list length to strong-value multiplicity;
plain or unrelated values are excluded from this layer's valid incoming lists.

Each present shape contributes one holder per position, once for the view.
Saved frames contribute their previous scalar-cell IDs. Escaped element
references contribute captured cell IDs. These three inventories determine
the maintained global cell-holder counts. A view record adds no additional
strong array owner, and another incoming value in the same view does not
reattach all its children.

Two positions or two views can retain the same scalar cell. The cell is
occupied once, while its holder multiplicity can exceed one. This layer admits
text-valued cells only; object-valued cell contents must later contribute
referent ownership once per occupied cell, using the preceding scalar rules.
No arbitrary child-object graph or cycle treatment is established here.

The initial tasks hold independent strong values. This must not be generalized
to counting the same strong scalar-cell contents once per task that reads it.
Shared parent-cell ownership and its connection to view admission remain a
separate obligation.

## Operations on the shared heap

Ordinary writes resolve the selected view's actual cell ID and update that
shared scalar cell. Peers selecting that same cell see the change. A local
entry instead allocates a fresh text cell, changes just the selected task's
binding and records its previous cell and signed selector. The previous cell
can still be selected by another task or retained by an alias.

Entry transfers the previous position holder into the saved frame and acquires
one target-frame owner. Exit restores the selector against the current shape,
releases the cell actually displaced, then releases the frame's target owner.
The shared cell counter protects cells still held by another view, saved frame
or escaped reference. Saved state is a cell identity, so a peer's ordinary
write can change what the later restoration observes.

A separate structural `rebind` command replaces a selected position with a
fresh cell without arming a local frame. It is an explicit view/provider edit,
not ordinary Perl scalar assignment. Its purpose includes distinguishing two
persistently different task views at finalization. This bounded command is not
a complete elaboration of Perl deletion, array extension or shape mutation.

`TextArena` factors the shared text-cell kernel through `HolderDetach`.
Counter positivity agrees with occupied storage. Final holder release loads
and tombstones the cell; nonfinal release keeps its contents. Batch detachment
consumes every positional occurrence, including duplicates. Generic proofs
preserve the actual payload of every cell with a remaining holder, rather than
merely establishing that some value is still present. Fresh allocation also
preserves every previously occupied cell's payload.

## Retirement and finalization

After an incoming value or local frame is removed, the releasing view remains
staged until the global counter's last-owner test:

1. If the task still owns the array, keep its view and all child holders.
2. If that task has no owners but a peer does, detach only the releasing view's
   shape holders. Do not destroy the array or expire its weak identity.
3. On the final global release, read the destructor's selected element through
   the releasing task's current restored shape and the shared heap. Record that
   destruction, retire weak identity and detach the final view's shape holders.

The finalizer's task-view choice is an explicit proposed async policy. Ordinary
sequential Perl has no built-in task scheduler that could choose between these
release orders. Destructor code is still an atomic, read-only observation of
one selected array element. No general callbacks or relative observable order
between weak retirement and final child detachment is proved.

An escaped element reference retains its scalar cell without retaining the
array itself. Thus the final array view can disappear and its weak observer
can expire while a captured child value remains usable. Its later scalar-cell
release does not run array destruction a second time.

The runtime checks local-owner exhaustion through two list-empty tests. The
owner sums and flattened child inventories are specification work and counted
initialization, not algorithms executed at a task switch or final-owner test.
Initialization computes the owner total before constructing the registry
closure. The counter-initialization theorem alone does not validate arbitrary
admission inputs; fixture proofs establish the actual cells and task views.

## Checked schedules and source evidence

Every finite successful modeled schedule preserves exact global array counts,
exact cell-holder counts, occupied-text-cell coherence, strong incoming-value
types, view presence exactly when local owners remain, and weak-registry
liveness exactly when global owners remain.

The two-task constructions check:

- A and B initially select the same base cells. B's ordinary write updates A's
  saved previous cell while both private local temporaries stay distinct.
- A loses its incoming value and exits its frame first. Only A's view retires;
  B's private temporary and saved previous cell remain valid.
- B's frame can become the last global owner. Its exit restores `peer` before
  the single `D(peer)` event, weak expiry and final cell cleanup.
- Permanent view-local rebindings give A and B different observed values.
  Reversing release order yields `D(A)` versus `D(B)` from actual cell reads.
- More incoming copies in one view increase array ownership without copying
  storage or attaching additional child inventories.
- Duplicate position IDs consume every holder occurrence. This is a valid
  admitted alias topology, not a claim that an ordinary array literal creates
  such scalar-cell aliases.
- A captured cell in an already retired peer remains readable even after the
  final array view dies. Missing incoming values cannot recreate a retired view.

Probe 146 supplies a separate ordinary single-task Perl comparison:

```
inside=temp/old restored=old D(old) after=gone/old done
```

It captures an element before `local`, observes the temporary separately from
that old cell, restores the old value, then destroys the array while the
escaped cell remains alive. All event intervals are rendered. The two-task
schedules above are Lean constructions, not Perl async observations.

## Admission policy, costs and open design choices

This slice admits its initial views explicitly, before executing locals, and
provides no re-admission command. Retiring a task's last view discards its
structural edits. A globally live weak array may therefore have no readable
view in that retired task. Such access returns an unsupported model result;
it is not a promised Perl exception or an inferred fresh base view.

The successor `ViewAdmission` supplies explicit authorized fresh admission
from an unlocalized donor, weak reacquisition and active frame-only weak
upgrades. Its finite schedules compose with this layer; see VIEW-ADMISSION for
proofs, costs and the deliberate loss of prior structural edits on fresh
re-admission. Retaining non-owning associations would need a different policy
with explicit child-lifetime and cycle costs.

Retirement makes one counted cell release per outgoing shape occurrence.
Whole retirement is not generally linear in shape length: list-backed cell
lookup/set, radix-key construction and task-function histories have separate
costs. Initialization enumerates admitted roots. These results do not prove
cheap task creation, fork, cross-task first admission or message delivery.
Movement of an already retained task and selector switching do not perform
those attachment/retirement operations.

Native task/view maps, compact persistent sharing of child inventories and
bounded reclamation need further representation refinements. A shared view-node
DAG may avoid repeated attachment work, but its ownership relationship to
scalar cells and observable destruction must be proved; host backing reference
counts cannot simply replace logical owners. Commands here are atomic; no
suspension during bulk teardown, native parallel counter protocol or weak
upgrade race is modeled.

Next connect dynamic parent cells, copied values and the mixed tagged cleanup
stack to an explicit admission protocol, generalize the object/child domains,
and refine persistent metadata storage without changing these ownership laws.
