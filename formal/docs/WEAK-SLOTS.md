# Weak values hidden in saved local state

A weak-valued scalar saved by `local` remains weak. Its referent may die while
the value is buried. The saved value then observes as undefined when restored.
This must work even if many tasks retain saved frames. The new construction
uses generation-tagged weak handles and shared liveness observation to avoid
visiting every saved slot when an object dies.

## Checked representation and refinement

`WeakSlots.lean` represents undef, text, strong handles and weak handles.
A handle has a physical index and a generation. Strong values contribute to
the direct-owner count; weak values contribute zero. Saving/restoring a value
moves its raw tag; it does not perform an ordinary scalar copy. Copying a live
weak value into a new scalar strengthens the copy; copying an expired one
produces undef. These are different operations.

Weak reads consult the current shared registry. An expired raw weak tag observes
as undef with a false weak flag, even though the raw saved payload is unchanged.
Retirement has a generic refinement theorem: for any list of values, observing
them afterward agrees with explicitly clearing matching weak references from
their earlier observations. The theorem allows arbitrary list length, repeated
weak handles and unrelated values/generations. It also applies independently to
every task's saved-frame list. Selecting a retained task changes neither its
raw frames nor the shared liveness registry.

On last strong release, the restored slot is observed before retirement. In the
same-target case, a temporary strong reference replaces a saved weak reference
to the same object and becomes its last strong owner. Exit restores the weak
tag, invokes destruction while it still observes as weak and defined, then
retires the generation. Later reads see undef. This is an atomic observation
summary for the nonresurrecting fixture, not execution of arbitrary destructors.

A count-only embedding connects the earlier strong-value ledger to this tagged
representation: each embedded value and arbitrary owner list preserves strong
count/multiplicity. It does not prove full transition equivalence, object
allocation correctness or preservation of a global ownership graph.

## Concrete registry cost and reuse boundaries

`WeakRegistry.lean` implements liveness using the existing persistent radix tree.
A physical object index selects at most one live generation. Lookup compares
that generation with the handle. Retirement checks the generation and erases
only a matching live entry. A delayed retirement for an old generation leaves
its replacement intact.

For an injective encoding of physical indices, the table's retirement refines
the abstract registry operation and hence the arbitrary-slot clearing theorem.
The checked cost is at most one key path for lookup and two key paths for
retirement, independent of the number of weak slots or saved frames. Generation
comparison cost, key construction and lifetime of table/backing nodes are
separate. A bounded key width is an additional encoding assumption.

Publication rejects an occupied index. Its caller must supply a generation
never previously used at that index. The theorem that reuse cannot revive old
weak handles explicitly requires different generations. Republishing the exact
same handle could revive a stale weak tag; the model does not provide the
allocator's generation-history invariant, finite counter exhaustion policy or
native atomic synchronization. Erasing a table entry alone does not remember
which old generations have been used.

The registry is shared current state, not a task-local liveness snapshot. An
old registry snapshot could make an expired weak reference appear live. Runtime
read mediation must enforce this just as callback resume must use the current
shared heap. Concurrent weak promotion, destructor execution and publication
need a protocol beyond this atomic model.

Determining the last strong owner remains separate: the current ledger counts
owner values by a mathematical list scan. The registry bounds do not imply an
efficient refcount implementation, constant-time last release, or bounded
arbitrary destructor work. They establish that invalidating arbitrarily many
buried weak values does not inherently require walking them.

## Evidence and explicit limits

Probe 131 now has an executable comparison: a surviving referent restores as
weak; a referent that dies while saved restores as undef. Probe 135 compares the
same-target strong-temporary/weak-saved destruction ordering. Earlier lifetime
probes remain unchanged and passing.

Probes 132-133 remain observations for topic and argument aliases. Probe 134
exposes the saved-cell boundary: a raw value is insufficient when a preexisting
reference can edit the hidden scalar. The original construction here covers the
unaliased saved-value slice; CELL-OWNERS now extends it to that selected writable
cell case. General reentrant and shared-callback-pool ownership remain open.

Raw strong handles supplied by callers must designate live objects; the model
does not validate a complete object allocator or rule out fabricated dead strong
IDs. Weak generation metadata does not by itself prove object reachability,
resurrection, cycle behavior, destructor exception rules or global/concurrent
teardown. Read ALIASES for the broader alias audit and LIFETIME for ownership
requirements.

The subsequent CELL-OWNERS layer now extends tagged contents to stable cells
and compares the writable saved-cell case in 134. Its holder/occupancy invariant
and count laws distinguish retained scalar aliases from copied reference values.
It reuses these weak observations but still does not compose the complete
callback pool, aggregate views and lifetime model into one theorem.
