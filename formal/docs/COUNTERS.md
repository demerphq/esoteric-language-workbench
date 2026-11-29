# Counter-driven scalar ownership

The shared scalar model now has an executable counter-driven implementation
of all eight commands in its bounded `CellOwners.Action` language: local
entry/exit, capture/copy, their releases, raw cell replacement and output.
It does not enumerate tasks, cell holders or object owners. Lean proves that
any finite command schedule agrees with the earlier scanning reference model,
including failure, while keeping both tables exact.

This removes one particular source of global scans from the candidate core.
It is a bounded ownership refinement, not yet a complete lifetime mechanism
for task-relative aggregates, callbacks or arbitrary Perl object graphs.

## Two different counters

The holder table counts binding, saved-frame and captured cell handles across
the fixed finite task pool. The object table counts strong reference values:
one contribution per occupied scalar cell, plus every task's independent
copied value occurrence. Weak values contribute none. Two aliases of one cell
therefore increment the holder count without duplicating its content's object
ownership. Copying its reference value increments the object count instead.

`OwnershipCounters` implements lookup, acquisition and checked release over
`Views.Tree Nat`, with separate injective key encodings for cells and objects.
Release at zero fails. Release at one erases that entry and reports `last`;
larger counts decrement and report that an owner remains. The generic laws
prove the exact decrement, unchanged counts for every other key, and that
`last` is true precisely for an input count of one.

`CounterRelease.bootstrap` scans a supplied reference state once to construct
both tables. Its theorem counts each actual occurrence, including duplicate
holders and independent copied values. This is preparation work; it is not
part of selection or the counter-driven acquisition/release paths. The earlier
release-only examples prepare local entry, sharing, value copying and scope
exit with the reference executor before bootstrapping. The new acquisition
examples bootstrap before their tested captures and copies. `CounterScopes`
now bootstraps once before local entry, mutation and exit as well. Its fixtures
use the counter executor for all setup after that point. Admitted cross-task
cell sharing can use capture of the sender's current identity; source authority,
task spawning and ownership-transfer messages remain separate contracts.

## Actual acquisition operations

The `CounterAcquire` capture action validates that the supplied scalar cell is occupied,
pushes its identity into the executing task's capture registers and increments
only its holder counter. Repeated aliases do not copy the cell contents or add
another object-reference owner. No new cell is allocated.

`copyValue` also validates the cell, then applies `WeakSlots.copyValue` using
the current shared registry. The copied result is pushed into the task's
independent value registers; its object count increments only if that result
is strong. A live weak source produces a strong copy. An expired weak source
produces an actual `undef` register that can be dropped normally. An occupied
`undef` cell likewise permits copying and capturing; a missing or tombstoned
cell rejects both operations. Validation precedes the returned state update.

These primitives accept already admitted scalar identities. Occupancy is not
a proof of source access authority, a general lvalue evaluator or a complete
model of topic and argument aliases.

## Actual release operations

`dropCapture` pops one actual capture from the executing task's private
registers. It decrements that cell's holder counter. If holders remain,
neither the cell contents nor object counter changes. On the last holder,
it reads the cell's old contents, tombstones the cell, then releases that
one content value. A strong content decrements its object's counter and
triggers destruction only on its last owner.

`dropValue` pops one actual independent value occurrence and releases it.
Nonobject and weak values require no object-counter change. Empty registers
fail. Counter underflow fails rather than inventing a release.

The runtime call graph is the three modules' `run` / `step`, `localContext`, `CellPool.commit`,
`releaseCell`, `releaseValue`, the radix counter primitives and `destroy`.
It does not call `CellPool.snapshot`, peer summaries, owner-count folds or
the scanning executor. Acquisition also calls `WeakSlots.copyValue` and the
counter acquisition primitive. The scan functions remain specification measures and
proof comparison targets. `localContext` reconstructs only the current task's
private payload over current shared cells and liveness.

## Writes and local scope transitions

`CounterScopes` handles writes by first checking the target cell exists. It
installs the admitted replacement and acquires the new value's strong count
before releasing the displaced value. The pointwise balance equation is
`old count + owns(new) = post-write scan count + owns(old)`. The proof derives
it from replacement of that actual occupied cell, then reuses verified value
release. Assigning the sole strong reference back to itself never exposes a
zero count. A destructor observes the already installed replacement when its
destination is the current binding.

Local entry appends a fresh occupied scalar and selects it, while moving the
old binding identity into the saved stack. That transfer adds no holder to
the old cell: one current holder becomes one saved holder. The fresh cell
gets one holder and contributes its content's strong owner, if any. The
entry-delta proof counts these actual occurrences; a separate theorem derives
zero prior holders at the allocation index from coherence and cell bounds.
Appending preserves older cell contents and never reuses tombstoned IDs.

Local exit first restores the saved cell identity and pops its frame. It then
releases the outgoing current holder through the existing counter path. A
peer-held temporary therefore survives exit. If it loses its final holder,
its contents are released only after restoration, so the destructor observes
the restored binding. The delta removes one holder occurrence even when an
admissible noncanonical saved stack restores the same current cell; it does
not mistakenly tombstone a still-held scalar. Empty saved stacks fail.

Write/entry inputs here are already evaluated, admitted raw tags. Installing
`.weak H` preserves that weak tag; ordinary copying from a weak source must
use `copyValue`. This is not a Perl assignment evaluator, a weaken builtin,
an object allocator or a proof of strong-generation validity.

Destruction retains the preceding model's atomic observation: observe the
releasing task's current binding, record the event and retire shared weak
liveness. This models the selected nonresurrecting fixtures. It does not run
arbitrary destructor code. The logical task performing final release supplies
the dynamic context; this remains a proposed async policy.

## What the refinement establishes

`Counted` requires the two concrete tables to equal the reference state's
holder and strong-value multiplicities at every key. Cell coherence separately
requires every retained holder to resolve and every occupied cell to have a
holder. Neither condition asserts that every supplied strong object handle
was allocated with a valid live generation.

The public action proofs start from these ordinary invariants. They derive
the intermediate count discrepancy by popping an actual source occurrence;
the caller does not supply a desired counter delta. The cell proof also
derives that tombstoning removes exactly the cell's one content contribution.
Each successful result has exact counters, and its complete pool projection
equals the reference result: cells, task payloads, selection, event log and
shared weak liveness. Failure is reflected as well.

`finite_release_run_refines_reference_and_keeps_exact_counters` lifts the
release laws to arbitrary finite task schedules. `CounterAcquire` extends
that result to mixed acquisition/release schedules through
`finite_acquire_release_run_refines_reference_and_keeps_exact_counters`.
Acquisition deltas follow the actual pushed holder or copied output value;
they are not arbitrary increments supplied as proof hypotheses. Both
runners select the requested logical task before each step. Every returned
state has exact counters and coherent cell topology. Task selection itself
keeps both counter roots unchanged.

`CounterScopes.finite_scalar_run_refines_reference_and_keeps_exact_counters`
now covers every finite schedule of the bounded scalar command language,
including arbitrary interleaved writes and scope transitions. No scan-based
preparation is required for those commands after the initial bootstrap. The
separate positive-counter theorem derives that any successful scalar step
leaving an object counter positive preserves that object's input liveness
bit. It does not claim that the bit was true initially.

The closed two-task construction checks both possible value owners and both
release orders. Alias-first release kills the cell while its copied value
keeps the object alive. Value-first release leaves the cell as the last object
owner; the final alias drop then erases both counters, tombstones the cell,
records destruction in task B's context and expires the peer's weak read.
A duplicate-capture example checks that dropping one of two aliases leaves
the object count unchanged. Negative controls reject an absent holder count
and an absent object count reached through the last-cell path.

New fixtures start from one bootstrap before the tested acquisition. A new
duplicate capture increments holders without increasing object ownership.
Two schedules branch from the same last-strong-value state: copying the weak
observer first keeps the object alive after the original value is released;
releasing first makes the later copy `undef`, without republishing liveness.
Dropping those respective copies either destroys once in task B's context or
leaves task A's earlier single destruction unchanged. Captured sources are
resolved from actual registers at execution, not substituted numeric cell IDs.

The scope fixtures begin before localization with one bootstrap. They check
sole-owner self-assignment, replacement-before-destruction, a saved weak cell
restored before its temporary strong owner dies, and a temporary retained by
a peer capture after exit. Writing through the peer's actual capture then
destroys in the peer task's current binding context, independently of the
destination cell. Dropping the resulting text-valued cell causes no second
destructor. Another control restores the same cell from a repeated saved
identity and verifies that only one holder disappears.

These failure results describe a pure `Option` computation: an invalid path
publishes no returned state. They do not prove native transactional rollback,
atomic publication or race freedom. A failed multi-action run retains neither
its earlier event trace nor a failure reason in its return value. Agreement on
failure does not undo previously executed destructors or establish identical
diagnostics. Every successful prefix separately has exact state/event agreement.

## Costs and remaining work

One counter acquisition or release uses at most two key paths, each bounded
by encoded key length plus one. A capture drop touches one holder count and,
on last-cell strong release, one object count. It therefore performs no
owner-enumeration work proportional to the number of suspended peers. Capture
acquisition touches one holder entry; strong value copying touches one object
entry. Neither updates the unrelated table. Non-strong copies add no object
entry. These use the existing generic acquisition path bound.

A write performs at most one new-value acquisition and one old-value release.
Entry adds one holder count and at most one object count. Exit touches one
holder count and, on last-cell strong release, one object count. These facts
follow from the executable call structure and the primitive path bounds;
there is no whole-command instrumented cost theorem.

These bounds concern radix-node operations only. Cell lookup/tombstoning,
length and append are still list-backed, task maps are functions, event append may traverse history,
and weak retirement uses the preceding model's registry representation.
Encoding, arbitrary-precision integer arithmetic, allocation and native
synchronization have no end-to-end bound here. The examples use simple unary
keys to make their injectivity proof transparent; they are not a production
key-encoding recommendation.

`Counted` is pointwise observable exactness. It does not prove canonical table
shape, absence of stored zero/unreachable keys, memory retention bounds or
finite-counter overflow safety. Erasing a last-owner key is checked as an
operation, not a global storage theorem for every admissible input table.

ELEMENT-OWNERS joins two admitted radix entries and their saved roots to these
counters; ARRAY-OWNERS adds the isolated dense-array case. Arbitrary hashes,
combined hash/array ownership and reentrant callback environments remain open.
Persistent backing-node ownership must remain distinct from
logical Perl value ownership. Fresh generation allocation, general destructors,
resurrection, cyclic graphs and parallel final-owner/weak-read races remain
separate obligations. These scalar fixtures introduce no new Perl oracle
claim; ARRAY-OWNERS subsequently adds the array destruction comparison.

In particular, weak copying and final release here are abstract atomic steps.
The two checked serial orderings do not implement a race-safe native weak
upgrade. `Counted` plus cell coherence does not imply that every live registry
bit already has a strong owner. No general acquire/drop identity law or
fresh-generation publication contract follows without additional validity
conditions.

`OwnerProjection` now proves that fast cell/value release and restricted scalar
steps commute with attaching arbitrary fixed saved-holder lists, including
the full Option result, events and counters. A mixed provider can therefore
keep its aggregate roots in native view/frame structures and project them into
the scalar ledger only for proof. It must initialize from that projected state
and apply the release law with the post-restoration roots; bootstrapping an
empty raw ledger would omit real owners. This lemma alone does not establish
the mixed provider's root deltas or captured-container lifetime.
