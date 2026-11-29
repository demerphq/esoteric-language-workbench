# Frame-owned target lifetime

A localized element needs two distinct retentions: the saved scalar cell and
its target container. A frame can keep the old cell intact yet fail to restore
it if the containing array dies after an ancestor is rebound. Keeping every
cataloged container permanently alive, as the preceding mixed-path model does,
hides this case.

`TargetLifetime` supplies a bounded lifecycle component without permanent target
pins. It admits one array, text-valued scalar cells, one incoming parent edge
and nested local frames. The parent bit means the last admitted parent owner;
it does not represent an entire hash graph. Each frame contributes one logical
strong target hold. Physical persistent backing contributes none.

## Checked ownership and cleanup

The runtime target counter uses the existing concrete radix counter library.
Its specification is the parent edge (zero or one), the number of pending
frames and strong tracked-target occurrences in the real copied-value registers.
The original fixtures leave those registers empty; TargetCopies supplies their
copy/drop operations. Successful entry, parent rebinding and exit preserve this equation,
as does every finite successful sequence of those actions. The equation is a
proof inventory; release uses the counter rather than enumerating owners.

Array shape positions retain scalar-cell identities. Each saved frame retains
its previous scalar cell separately from its strong target hold. Additional
incoming array edges do not duplicate the array's child-holder inventory.
Entry transfers the previous element to a frame and installs a fresh text cell;
an occupied proposed fresh location is rejected before publication.

Exit has the following order:

1. Resolve the saved selector against the captured array's current shape.
2. Publish the restored previous cell and pop the frame metadata.
3. Reclaim the displaced, unaliased text cell.
4. Release the frame's target hold through the incremental counter.
5. On the last target release, read the destructor's selected element through
   the actual restored shape and cell heap, and record that observation.
6. Produce the final state with the target's weak identity retired and its
   outgoing child cells detached. Those two updates are atomic in this model;
   no observable ordering between them is proved.

The generic restoration theorem establishes the restored cell identity and
preservation of its current contents. Every remaining child cell is preserved
by the displaced-cell reclamation. This component explicitly rejects an
outgoing cell that is still selected elsewhere in the restored shape or saved
frames, rather than erasing an aliased cell. It does not replace the preceding
alias-aware scalar counter implementation.

The last-release theorem invokes the same finalization path whether the last
owner was a frame or the incoming parent. A positive remaining target-owner
count preserves shape, cells, registry and events. Given exact pending
accounting, a last release implies no parent edge and no remaining frames.
Teardown clears every cell in the current array shape and preserves every
cell outside that shape. No blanket invariant establishing coherence for all
arbitrary input heaps is claimed; the generic safety laws describe these
admitted transitions and the executable fixtures check their selected cells.

The destructor is an atomic, nonresurrecting, read-only observation. Its payload
comes from a real element lookup, not a supplied destructor string. Weak reads
use the stored observer value and current shared-generation registry. The inside
read dereferences that observer, checking both weak liveness and target identity;
expired and wrong-generation observers cannot read the admitted array. There is
no claim about arbitrary callback execution, weak upgrade races or native
atomic release.

## Executable evidence and controls

Probe 139, independently written in ordinary Perl, observes:

```
inside=temp D(old) after=gone/new
```

The executable lifecycle projection matches this output. It reads the temporary
through the actual shape and heap while the frame alone retains the array;
after exit the destructor event contains the restored old value, the observer
is expired, and both original and temporary cells have been reclaimed.

Additional checked constructions cover:

- A surviving parent: the last frame restores `old` without destroying the array.
- Two nested frames after parent loss: the inner exit restores `temp` and keeps
  the target live; the outer exit produces the single `D(old)` event.
- Final parent loss without any frame: the same finalizer destroys and detaches.
- An unsupported selector: the operation fails without consuming the original
  pending hold. This is a pure Option boundary, not Perl exception semantics.
- An aliased outgoing cell and an occupied proposed fresh cell: each is rejected.
- Expired and wrong-generation weak observers: neither can read the array.

This is a **lifecycle projection** of probe 139, not an end-to-end formalization
of its source program. The disappearance of the last parent edge is an explicit
input. In the Perl source, rebinding `$foo[1]` also makes the old hash unreachable;
its outgoing `bar` edge must then be released. That parent-hash teardown is not
yet composed in this component. The subsequent ParentRelease wrapper now derives
that removal through actual root/bar values and supplies the executable 139
comparison; see PARENT-RELEASE. The replacement array here is separately retained fixture data;
its `new` output is read from that data rather than a shared mixed-path walk.
The prior `MixedOwners` construction proves actual typed path capture, but still
uses permanently retained containers. Those results are not automatically one
combined theorem.

## Costs and remaining integration

The target counter has the existing radix key-path bounds; this singleton
component uses the unit encoding. Selector resolution, list-based shape access,
the outgoing-alias admission check and child detachment have explicit linear
costs. Heap and registry functions are mathematical specifications without
native lookup/history bounds. No constant-time localization or teardown claim
follows. These costs do not require replaying the entire heap on a switch.

TargetTopology now proves dedicated text-arena occupancy and target
shape/registry/owner agreement across finite successful runs from valid states.
The original arbitrary-input claims above remain limited; these stronger laws
require the stated initial invariant. ParentRelease composes the unaliased
parent edge. Next, compose that release with the mixed-path heap and
alias-aware cell counters. Task-private container views must own exactly their
admitted child cells while those views are retained; catalog entries remain
nonowning. Extend the checked target topology to that larger heap.
Object-valued children need ordered recursive
release and destructor context. Arbitrary graphs, cycles, resurrection, captured element aliases in
this component, shape mutation, source elaboration and native concurrency
remain open obligations.
