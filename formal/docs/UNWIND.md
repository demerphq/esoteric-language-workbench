# One cleanup order for hash and array localizations

The ordinary-entry kernels now compose through `UnifiedScopes`. A single
pending stack holds tagged frames:

- Hash frame: captured canonical encoded key and previous raw override.
- Array frame: captured array identity, signed selector and previous scalar cell.

The legacy hash-frame list is required to be empty by the allocation invariant.
There is no auxiliary array-frame stack in the unified state. Hash entry and
successful in-range array entry allocate a fresh temporary and push exactly
one corresponding tag. The hash primitive takes a prepared place; elaboration
must supply an ordinary hash-entry target. This is not a universal localizer
for every constructor of Place.

## Actual successful prefix and pending suffix

`restoreFrame` invokes the existing provider operation: a current-view point
restoration for hashes, or current-shape signed-selector restoration for arrays.
`unwindStep` appends the full tagged frame to its observation trace only after
that restoration succeeds. It then removes the frame from the pending stack.

`partial_unwind_splits_actual_prefix_and_pending_suffix` proves, for every
finite run, that there is a completed prefix with both properties:

```text
final trace = initial trace ++ completed prefix
initial pending stack = completed prefix ++ final pending suffix
```

The prefix comes from the actual step trace. It is not a supplied proposed
restoration order. Repeated equal frames keep their multiplicity. Completed
unwinds therefore have exactly the original pending sequence, which is in
reverse entry order because entry pushes at the head.

If the modeled array restoration cannot resolve its selector in range, the
state becomes `blocked`. The failed frame stays at the head, older frames stay
behind it, and already completed restorations remain applied. Further unwind
ticks leave that state unchanged. Arbitrary callers constructing a different
state are not covered by this absorbing-state law.

This stop is an unsupported modeling boundary, not an assertion that ordinary
Perl throws or abandons cleanup there. Perl may extend an array in cases this
provider still does not implement.

## Scope boundaries, reasons and suspension

`unwindTo depth` requests enough steps to retain the given number of outer
frames. If the boundary is within the initial depth and no unsupported case
blocks the run, the remaining frames are exactly the corresponding suffix.
This checks a caller-supplied catch/scope boundary; it is not a source parser
or a general catch-handler semantics.

Pure cleanup preserves the current heap contents and scalar supply. It
preserves the supplied exit reason as well. Normal exit, a body exception and
whole-task cancellation can use the same pure restoration operation; this does
not establish cancellation delivery inside callbacks, destructors or catchable
cancellation. The example explicitly observes a thrown reason at a catch,
marks it handled and later exits the outer scope normally.

For any finite tick/pause/resume schedule, the entire work state equals an
uninterrupted run with the same runnable ticks. This includes the mixed stack,
provider views, restored trace, heap, supply, reason and blocked flag. The
allocation invariant also survives suspension and successful/blocked unwind.
No fairness or termination of unmodeled providers is inferred.

## Allocation roots and examples

The invariant bounds both frame kinds, captured references, current raw hash
and array views and base entries/shapes below the fresh-cell supply. A removed
array cell still saved in a frame is therefore protected from allocation alias.
Entry, reference capture, writes through captured roots and unwind preserve
these conditions. The whole alternating example is checked from its initial
invariant through capture, entry, body writes, partial catch and final exit.

Probe 125 independently runs ordinary Perl 5.44 with outer hash, array, same-key
hash and second-array localizations. Its body throws into a catch inside the
outer hash scope. It mutates saved cells through old references and retains
references to every temporary. The independently elaborated model matches:

```text
body:deep|mid|inner
caught:unwind|outer|outer1+|inner0+
after:old0+|outer1+|inner0+|deep|mid|inner|outer
```

The model separately checks the exact heterogeneous trace and pauses between
provider kinds. A blocked example first restores the inner array and hash,
then encounters an unsupported shortened array. The failed array frame and
outer hash frame remain pending, and the completed prefix stays applied.
That blocked example has no ordinary-Perl equivalence claim.

## Limits and performance

These are pure ordinary hash entries and dense existing/in-range array entries.
EffectfulUnwind now composes those restorations with resumable callbacks in one
prepared stack. Source arming, reentrant locals and callback-root safety remain
open; see EFFECTFUL-UNWIND. This ordinary kernel's proofs do not imply those
additional properties.
UnifiedPool now supplies the ordinary shared-pool invariant covering every
peer array root/frame for its command set; see POOL for boundaries.
Holes, extension, autovivification and arbitrary source evaluation order remain
outside this result. Canonical encoding must remain stable across entry and
restoration, with distinct keys for distinct simultaneously queried places.
The array provider retains its fixed-base explicit-shape-override limitations.

The trace is specification instrumentation: its current list append can walk
previous history, and its recorded historical cell IDs are observations rather
than dereferenced program roots. `unwindTo` also computes list length. There is
no new claim of constant or linear native cleanup latency here. Actual provider
work, shape-list length/index/replace, trace construction and reclamation must
be charged separately from selecting retained continuation handles. A runtime
need not retain this audit trace. The existing selector theorem still concerns
selection without traversing saved views or replaying cleanup.
