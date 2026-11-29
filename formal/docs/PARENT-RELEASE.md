# Parent hash teardown and target retention

The bounded parent-hash join removes the manually supplied parent-edge drop
from probe 139's executable comparison. Overwriting the root slot releases its
actual old hash value. On the last hash owner, teardown reads the strong array
handle stored in `bar`, detaches that unaliased cell and releases its target
edge. A pending element-local frame then supplies the array's remaining owner.
Its eventual exit restores the element before the array destructor reads it.

This is a sequential typed elaboration of one root slot (`$root[1]`), one old
hash entry (`bar`) and two array targets. Root-array indexing and arbitrary
mixed paths are not reimplemented here. The prior mixed-path executor and
its task-private aggregate views still require a separate integration.

## Two ownership equations, plus the actual edge

`ParentRelease` counts old-hash owners using the concrete radix counter:

```
old-hash owners = actual root-slot occurrence + retained hash-alias occurrences
old-array owners = one occupied strong bar edge + pending frame target holds
```

Aliases to the hash share its one occupied `bar` cell. Retaining another hash
alias increments the hash counter and leaves the target counter unchanged.
Root assignment acquires incoming ownership before storing it and releasing
outgoing ownership, so self-assignment cannot transiently finalize the hash.
Unsupported incoming kinds and retired admitted hash handles are rejected.
Replacement containers remain separately retained catalog objects; their final
ownership and teardown are outside this component.

Successful root writes, alias retention and alias release preserve the exact
hash counter. Finite successful parent programs preserve that equation and the
target's topology, exact target count and liveness laws. A separate
`EdgeAligned` invariant proves that the target parent bit is true exactly when
`bar` actually contains a strong reference to that target. Every successful
modeled step preserves it, and the actual initial state satisfies it. The
counter invariant by itself is not a claim of complete heap-graph validity.

Final hash release reads the actual saved entry value, checks its full target
handle and retires the old hash in the same registry used by the target. The
subsequent target release receives that updated registry. Target cleanup
preserves other registry bits, so it cannot undo parent retirement or retire
a replacement generation. Weak observers of both hash and array distinguish
their different death points in the executable constructions.

The low-level `retainHashAlias` action requests an already available old-hash
handle; it is not a general source evaluator. The fixture captures that handle
from its actual root slot. Its self-assignment branch similarly passes the
actual root value into assignment. Both initial localization and final
replacement reads follow actual root and hash-entry values, with handle/kind
and liveness checks; incorrect replacement data cannot bypass that path.

## Reachable target topology

`TargetTopology` strengthens the preceding lifecycle component. At completed
operation boundaries, it requires:

- The incremental target count equals parent plus frame owners.
- A text cell in the dedicated target arena is occupied exactly when its
  logical shape/frame holder count is positive.
- Target shape presence and the target registry bit each agree with positive
  target ownership.

Successful entry, exit and last-parent release preserve all these properties,
as does every finite successful lifecycle execution. Entry's fresh-cell check
prevents overwriting an occupied cell. Restoration changes holder occurrences
by precisely the displaced cell; the alias guard prevents reclaiming it while
another admitted holder remains. Last release implies no pending frames, which
allows final shape detachment without dangling saved-cell holders.

`ExactArena` is an occupancy/multiplicity relation, not a uniqueness theorem.
It describes the dedicated text-cell arena; a larger shared store may contain
unrelated arenas. The replacement array is read-only text fixture storage,
without modeled writable scalar identities or element aliases. Counter-release
intermediates can temporarily have a removed edge awaiting its decrement;
public-boundary liveness is not demanded of those intermediates.

## Independent observations and checked constructions

Probe 139 now compares the parent-triggered cascade, including the real visible
array destructor's restored `old` payload. It no longer supplies parent-edge
removal as an independent command. The earlier lifecycle-only construction
remains a useful component-level control.

Probe 140 uses unblessed arrays. Its comparison is a **snapshot projection** of
weak hash/array liveness, weak-array dereference and the current root path:

```
plain inside=-A:temp/new after=--:-/new released=--:-/new
alias inside=HA:temp/new after=HA:old/new released=--:-/new
self inside=HA:temp/temp after=HA:old/old released=--:-/new
no-frame inside=--:-/new after=--:-/new released=--:-/new
```

The wrapper reuses the component's tracked array-destruction event, which
probe 140's snapshot renderer does not print. No exact destructor/event-trace
refinement is claimed for those unblessed fixtures. Probe 139 separately
compares its blessed array's visible event.

For this alias-free reference, probe 141 exposes the ownership boundary:

```
inside=-A:temp/new after=-A:old/new released=--:-/new
```

A reference to the `bar` scalar cell lets its strong array value survive even
after the containing hash dies. The wrapper admits an unaliased `bar` cell and
cannot reproduce that case yet. Composition must release the hash's cell
holder through the existing alias-aware scalar counters; only final scalar
cell release drops its contained array value. Counting incoming object aliases
or retaining the entire hash is insufficient.
The AliasedParent successor now implements that read-only captured-cell case
and compares 141/142; see BAR-CELL-ALIASES. This executor remains its reference.

## Costs and remaining composition

Hash and target releases use incremental radix counters; each outgoing edge
is processed when its owner dies. There is no reachable-heap scan or graph
copy on a selector switch. This is not a native complexity theorem for the
whole program: text-cell heaps and the registry are function specifications,
array shapes are lists, the alias guard scans its admitted holder lists, and
event histories have list costs. Actual reclamation is charged to final
ownership release, not free scheduler work.

The bar-cell join and subsequent writable/copied-value extension are now checked
in AliasedParent and CapturedWrites; see BAR-CELL-ALIASES and WRITABLE-ALIASES.
Next combine retained task views with container-owned child inventories. Preserve
the distinction between logical ownership and shared persistent backing.
Arbitrary object-valued children, destructor callbacks/resurrection, cycles,
shape mutation, source elaboration, generation allocation, native races,
spawn/fork and complete provider coverage remain open.
