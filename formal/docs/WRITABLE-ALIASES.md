# Writable escaped cells and copied array values

`CapturedWrites` extends the checked bar-cell cascade with writes through an
actual captured scalar-cell reference and independent copies of its value.
An alias retains the cell; a copied array reference retains the array itself.
These operations must remain distinct after the containing hash dies and while
a pending `local` frame retains its originally captured target.

## One target-owner equation

The tracked array's incremental count now refines:

```
strong occupied bar value + pending target frames + strong copied values
```

`TargetLifetime.copies` is a default-empty list of real value registers, not
proof-only history. `WeakSlots.count target copies` counts each strong target
occurrence. Cell-holder multiplicity does not enter this equation. Two aliases
to the same occupied cell still provide one stored strong value; two independent
copies provide two additional array owners.

The existing lifecycle and topology theorems now quantify over these registers.
Last release excludes target-owning copies, rather than demanding an empty
register list. Plain text, undef and retained replacement-array values may
remain after the tracked target dies. Copied references do not multiply the
array's child-cell inventory or clone its payload in this mathematical model.
No Rust allocation or physical COW implementation theorem is claimed.

`TargetCopies` supplies counter-driven acquisition, copying, dropping and
parent-edge replacement. Copying an admitted live weak RHS produces a strong
value against the current registry; an expired weak RHS produces undef.
A stale strong target is rejected. This is serial command semantics, not a
native atomic weak-upgrade proof. Raw weak storage and `weaken` on bar contents
are not introduced by the writable-source adapter.

## Assignment ordering

A write resolves the actual captured ID and loads the occupied scalar cell.
The RHS value has already been supplied; the adapter copies/normalizes it
against current liveness and checks its admitted kind. This is a bounded
atomic assignment elaboration, not arbitrary effectful source evaluation.

The write then:

1. Acquires ownership for an incoming tracked-array reference.
2. Publishes both the new occupied bar value and its target-owner bit.
3. Releases the actual previous value from that published state.

The outgoing release must use `releaseTarget`, rather than blindly clearing
the parent bit. For old-array self-assignment, that bit now denotes the newly
installed value. Clearing it would discard a real remaining owner.

The generic replacement law balances the two actual value occurrences and
preserves exact counts, dedicated text-cell topology and target liveness.
The successful-write postcondition connects the new occupied value to the
published target bit. Cell identity, captured IDs and holder counters stay
unchanged. `some undef` remains an occupied scalar cell until final holder
release changes it to `none`.

The bar-cell detachment policy now also handles plain or non-target values
without decrementing the tracked array. It loads/tombstones through the same
shared detachment kernel. Lifetimes of non-target objects are outside that
kernel's one-target contract; source operations admit only the explicitly
retained replacement ARRAY, the tracked ARRAY, text and undef. Live HASH
handles, wrong generations and expired strong targets are rejected.

## Copied values and restoration

Copying a captured value loads the actual cell through the saved ID and pushes
its normalized value into the independent register list. It acquires an array
owner without adding a scalar-cell holder. Copying a copied value reads the
actual register and acquires another occurrence. Dropping a copy consumes that
register's own value; only a strong tracked target decrements its counter.

Writes through the bar reference do not retarget a pending element-local
frame. The old array keeps its saved selector and previous element cell.
After changing the bar to the replacement array, scope exit still restores
`old` in the old array. A copied reference can read that restored array even
after both the frame and the bar scalar cell have disappeared.

Reinstallation reads the surviving copied value and writes it through the
actual captured cell. The incoming owner is acquired while the copy remains
an owner. Dropping the copy then leaves the cell as the array's owner; final
cell release performs destruction. A bare handle to an already retired target
cannot perform that reinstallation.

## Checked composition and evidence

Every finite successful extended program from a valid state preserves:

- Exact old-hash counts from root and hash aliases.
- Exact scalar-cell holder counts and occupancy.
- The occupied bar value's tracked-array edge.
- Exact array counts, including each independent copied value.
- Dedicated array-cell occupancy, shape presence and registry liveness.

The base parent/cell commands are reused through `AliasedParent`; their finite
proofs now also apply when copies are present or the bar holds a non-target
value. The prior alias-free reference scenarios and probes 139-142 still pass.
No full-Perl source or arbitrary-graph refinement follows from this composition.

Probe 143 compares writes to a retained replacement array, occupied undef and
plain text, with zero, one or two copied array references. Its copied case is:

```
copy in=new/temp/new/temp out=old cellgone=old/copy=old D(old) final=gone/new
```

The copied reference remains usable after the cell is gone; only its final
release runs `D(old)`. Without that copy, frame exit runs `D(old)` immediately.
Duplicate copies delay death until both occurrences have been released.

Probe 144 compares reinstallation and self-assignment with a sole array owner:

```
reinstall in=new/temp out=old recell=old/old D(old) final=gone/new
self=old/old D(old) final=gone/new
```

Probe 145 overwrites the sole remaining array-owning cell, without any frame
or copied value. For replacement-array, undef and text writes, destruction
runs during the write; dropping the later cell holder adds no second event:

```
sole-write before=old D(old) post=new/gone final=gone/new
sole-undef before=old D(old) post=undef/gone final=gone/new
sole-text before=old D(old) post=label/gone final=gone/new
```

The renderer includes events across every interval between observations.
Cell and copied-value reads use their actual saved IDs/register values. Weak
old-array observations consult the current registry; replacement reads follow
the actual root path. Additional checked controls cover live/expired weak RHS
normalization, non-target registers surviving target death, missing captured
slots, a live wrong-kind HASH and a retired strong target. Those additional
controls are Lean constructions, not extra Perl oracle comparisons.
The modeled destructor reads its own selected array element only. Publication
and event ordering do not establish a refinement for callbacks reading the
new bar contents or weak state during the destructor; those observations need
a richer callback model.

## Scope and costs

The bar is one stable singleton scalar-cell identity. Only the old array has
modeled reclamation; the replacement array is retained, read-only fixture data.
Array elements contain text; shape mutation, escaped element-cell aliases,
arbitrary object-valued children, cycles and destructor resurrection remain
open. Destructor code remains the atomic read-only observation of the restored
selected element. No observable ordering between final weak retirement and
child detachment, native races or interruption inside callbacks is proved.

Runtime operations examine the actual selected value and update its maintained
radix counter. Owner inventories remain specification work. Copies and captured
registers are lists with positional/drop costs; array shapes and event histories
also remain lists, and heap/registry functions lack native storage bounds.
These results establish ownership ordering and payload retention, not native
throughput or whole-command constant latency.

The subsequent ViewLifetime layer now joins admitted task-relative arrays to
a shared text arena, with exact child-holder inventories and final release
through the selected view; see VIEW-LIFETIME. This is not yet an end-to-end
lift of the writable parent/cell cascade. Next connect dynamic parent ownership
to view admission and a broader graph, independently of physical persistent
backing. Migration and switching must retain roots without replaying locals.
