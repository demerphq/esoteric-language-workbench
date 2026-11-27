# Formal study handoff

Branch `codex/perl-formal-semantics` starts directly from workbench `main`
at af8e3a35e199273d47252e1979bbada465e4922e. Ruperl remains paused and unchanged.
The target is ordinary pure Perl, not XPerl. Do not inspect interpreter
implementation internals; use public language contracts and independent probes.

The user's central question is whether full `local` expressiveness can coexist
with efficient async/generator switching, especially arbitrary nested elements
and aliases. A package-stash-only construction does not answer it.

## Verified checkpoint

Lean 4.36.0 checks 338 named theorems. The actual all-theorem axiom report
accepts only standard `propext`/`Quot.sound`; no custom axioms or admitted proofs
are used. `make formal-test formal-oracle formal-review` passes: 93 build jobs,
30 live mainline Perl 5.44.0 probes and twenty executable model comparisons.
The combined offline review is `build/perl-local-async.html`.

Astra-high independently reproduced this checkpoint and accepted its proofs.
She also checked a callback failure followed by an unsupported ordinary
restoration in scratch Lean. No development work was delegated. Probe 126
compares the new dynamic unwind suffix; its prepared entry/body phase is not
claimed to be source-elaborated by the mixed effectful engine.

## Current construction

Canonical places separate container identity, selected scalar cell and typed
aggregate referent. Concrete radix views retain different task selections for
the same lexical hash or array. Alias access consults the selected task's view;
old scalar/reference identities remain distinct. Existing mixed parent paths
capture their final target once, even if a body later replaces an ancestor.

The ordinary hash provider restores one raw override in the current view,
preserving unrelated edits and inherited-vs-explicit distinctions. The dense
array provider restores a saved signed selector against the captured array's
current shape; old/temporary cells and their writes survive index changes.
Its shapes are cell-handle lists, not copied scalar payloads.

`UnifiedScopes` composes ordinary hash and array cleanup with one tagged pending
stack, requiring an empty legacy stack. Actual successful restorations form a
completed prefix; the failed/remaining suffix is retained at an unsupported
case. Partial depth-boundary unwind preserves outer scopes. Administrative
pause/resume schedules preserve full unwind state. Allocation bounds include
both frame kinds and captured roots, not just current containers.

`UnifiedPool` now puts those views/frames in task-private payloads over one
shared heap and allocation frontier. All modeled command interleavings preserve
every task's base/raw-view/shape/saved/captured root bounds. Separate theorems
prove fresh hash/array temporary and growth allocation preserves every older
cell's contents. The exclusive frame-only example allocates its saved cell
after the empty array bases, removes it from all other current roots, lets a peer
allocate/unwind and then restores it intact. Other branches check genuinely
out-of-order scope exit, intentional shared-cell writes and task-local blocking.

`EffectfulUnwind` now composes ordinary restoration with resumable provider
ticks on a single prepared mixed stack. An active cursor retains the current
request, code, ticket/occurrence and older frames; effective pending includes
that in-flight head. Ordinary cleanup consumes the actual post-callback
context, including effects before a throw. Starts equal completed callback
occurrences plus at most the active one, with positional multiplicity for
identical requests. Actual full-frame order, last callback error and full-state
administrative suspension laws are checked. A separate legacy-hygiene contract
is instantiated for the concrete provider; it does not imply allocation safety.

Probe 126 alternates ordinary and tied cleanup. DELETE sees the outer temporary
hash cell and still-localized array, writes that hash cell and throws. Older
STORE sees the write and restored array, then throws the final error. The
escaped ordinary reference retains the write after outer restoration. Tests
also check the pending-throw code, repeated requests and a model-only shortened
array injected between mutation and throw, which blocks older restoration
without losing the callback's write/error.

The prior full-method tied-hash preparation/install/body/restoration protocol
proof is still a separate component. Its save/install logic does not yet arm
these mixed frames. Reentrant locals, active-code/backend root bounds and
effectful integration into the shared pool remain open.

## Costs and contracts

Selecting retained continuation handles does not walk their views or replay
providers. Radix lookup/update/removal has checked key-path bounds; K bounded
updates construct at most K(W+1) path nodes. Deep hash-only resolution has a
conditional depth/key-width bound. Singleton-slot materialization has a separate
lower bound. These are handle/RAM operation counts, not native benchmarks.

The pool does not scan peers during allocation; global root quantification is
in the proof. Bases/encoding remain fixed, commands are abstract atomic steps,
IDs are unbounded natural numbers and maps are function-valued specifications.
No constant-time task-map lookup, parallel allocator, finite-ID reuse or GC
implementation is proved. Trace/list traversal and final-owner teardown costs
are separate. Array shapes retain explicit overrides even after unchanged
scope exit; no array sparse-retention/future-base guarantee is claimed.

Structural binding/shape changes are task-private; scalar contents can be
shared through references. This is a candidate extension policy, not Perl's
sequential answer to async structural conflicts. A blocked task absorbs its own
commands, while peer writes can still change its shared heap/frontier snapshot.
Blocking denotes unsupported model behavior, not a Perl exception promise.

## Next proof obligations

1. Bridge source save/install to exactly one armed mixed callback frame, and
   integrate reentrant localizations and code/request/backend root bounds into
   the shared pool. Prepared-frame order is now checked, not those contracts.
   Specify cancellation delivery before proving interruption of callbacks.
2. Complete array providers: holes, extension, shrink/out-of-range restoration,
   deletion/existence, splice and autovivification; refine efficient persistent
   sequence storage and shape-override retention.
3. Extend source access mediation, RHS/lvalue evaluation order, globs/special
   providers and general heap reachability. Specify spawn/fork inheritance,
   generator parentage/abandonment and external singleton/sharing contracts.

See MODEL/COVERAGE for the complete distinction between observed behavior,
assumptions, checked laws and exclusions. POOL, UNWIND and EFFECTFUL-UNWIND
describe the current integration boundaries. No complete full-Perl/async-local
theorem is claimed.
