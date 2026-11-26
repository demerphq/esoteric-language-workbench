# Formal study handoff

Branch `codex/perl-formal-semantics` was created directly from workbench `main`
at af8e3a35e199273d47252e1979bbada465e4922e. Ruperl remains paused and unchanged.
The question is efficient support for the full scope of ordinary Perl's `local`
across async/await and generators, including nested elements and aliases.
A package-stash-only model is insufficient.

## Verified checkpoint

Lean 4.36.0 checks 280 named theorems. The actual all-theorem axiom report
accepts only standard `propext`/`Quot.sound`; no custom axioms or admitted proofs
are used. `make formal-test formal-oracle formal-review` passes: 83 build jobs,
29 live ordinary Perl 5.44.0 probes and nineteen executable model comparisons.
The combined offline review is `build/perl-local-async.html`.

The scalar operational kernel covers dynamic binding, aliases, suspend/resume,
unwind and conditional inter-task noninterference. A retained-continuation
selector preserves all view/control/cleanup roots without provider events.
A persistent radix view proves lookup/update path bounds and at most K(W+1)
path constructions for K bounded-width updates, independent of store size.
A separate lower bound rules out cheap switching by materializing arbitrarily
many differing singleton slots. Costs use an explicit handle/RAM model,
excluding GC, callback work and OS scheduling; they are not benchmarks.

Ordinary hash-entry refinement covers arbitrary finite entry edits, deletion,
replacement, unrelated changes and rebinding the nested parent path. Array
restoration uses its saved positive/negative selector against current shape;
existing, in-range restoration and other-position laws are checked. Extension,
holes and a persistent sequence provider remain open. Astra's earlier separate
Perl enumeration matched 1,296 dense in-range array histories; 104 out-of-range
histories were explicitly excluded.

## Effectful callback and actual-trace bridge

`Callbacks` retains an active callback's request, ticket, resumption code and
completion handlers. Arbitrary finite administrative pause/resume schedules
erase to the same runnable ticks with identical full machine state and trace.
A pause after mutation and before a pending throw does not restart the callback.

The new adequacy bridge derives protocol execution from the completion history
in an actual terminating `begin`-to-halt machine trace. It does not invent a
matching history or assume arbitrary preexisting traces are well formed.
The suspended version transfers this result through any finite administrative
schedule. For `cleanupRequests`, the actual completions consequently preserve
all pending requests in order, including repeated requests; the final outcome
is the last cleanup failure, or the original reason if none failed. This is
conditional on termination, not a guarantee that arbitrary callbacks finish.

`TiedHash` models a full-method EXISTS/FETCH/STORE/DELETE entry protocol,
armed-before-install restoration, existing undef versus absence, nested
same-key cleanup and failures before or after mutation. Probes 107 and 115-117
compare actual model callback order, final exception and backend state with
independently captured Perl observations. See CALLBACKS for exact boundaries.

Astra-high independently accepted the callback checkpoint and this trace-linked
bridge, reproducing the build, 114-theorem audit, 21 probes and eleven model
comparisons. She found no blockers and made no development edits.

## Next obligations

`UnifiedScopes` now composes ordinary hash and array entry operations with one
tagged pending stack. Its invariant requires the legacy hash stack to be empty.
Actual successful restorations form a prefix of the original pending list;
the remaining suffix retains a failed unsupported frame and all older frames.
Blocked unwind ticks are absorbing. Successful depth-bounded unwind retains
the exact outer suffix, enabling an explicitly elaborated catch boundary.
The engine preserves current heap/supply, reason and allocation bounds across
arbitrary finite administrative suspension. It does not integrate effectful
callbacks or source-level catch/cancellation delivery.

Probe 125 alternates hash/array/same-hash/second-array scopes, writes old
references, throws into a catch retaining the outer scope, then exits normally.
The complete example pipeline preserves root bounds; computed traces record
the actual heterogeneous order and a blocked case retains a completed prefix.
Astra-high accepted and independently reproduced all 280 audits, 29 live probes
and nineteen model comparisons. No development work was delegated.
See UNWIND for trace/list costs, stable encoding and semantic boundaries.
The next composition gaps are effectful cleanup and a shared pool invariant
covering every peer array view and unified frame, alongside array completeness
and retention/sequence costs.

`MixedPaths` now traverses tagged hash/array hops through current entry and
array-shape radix views. The array provider stores dense lists of scalar-cell
handles, with base/raw-view allocation bounds and no use of legacy Heap.arrays.
Probe 123 localizes a hash target through an array then unshifts a new parent;
captured-target restoration and new-path observations agree with Perl.

`ArrayScopes` captures array ID, signed selector and prior scalar cell. Its
entry allocates a fresh temporary; successful exit resolves the selector on
current shape and preserves other positions/current core heap and supply.
Saved array-frame/captured cells remain roots even if removed from the array.
Probe 124 compares growth, old-reference writes, negative-index rebasing and a
post-exit temporary-reference write. Its complete pipeline preserves bounds.
See MIXED-ARRAYS for the fixed-base shape-override policy, list traversal costs
and explicit exclusions: holes, extension, general splice/autovivification,
peer-array pool invariants, effectful cleanup integration and efficient sequence storage.
No array sparse-retention or future-base inheritance guarantee is claimed.
Astra-high accepted the mixed and array checkpoints and independently
reproduced all 243 audited proofs, 28 live probes, eighteen executable
comparisons and offline HTML. She confirmed the documented linked-list costs,
fixed-base retention and the then-open unified-unwind/shared-pool obligations.
The ordinary heterogeneous unwind obligation is now handled by UnifiedScopes;
effectful callbacks and the full shared-pool invariant remain open.
No development work was delegated to the reviewer.

`HashPaths` now resolves arbitrary-depth existing hash-reference parent paths
through current heap/view accesses. Successful localization captures the final
canonical target, preserves allocation bounds and restores that target after
arbitrary modeled body edits without rewalking possibly rebound ancestors.
The conditional traversal-work bound is D*(W+2)+1 for D parent hops and width W.
Probe 122 compares a deep lexical path whose ancestor is rebound in scope;
the old captured container is restored while the new path retains its array.
The initial fixture has a separately checked allocation invariant. Mixed
array hops, autovivification, magic and source RHS ordering are still open.
Astra-high accepted this checkpoint, independently reproducing all 204 audited
proofs, 26 probes and sixteen model comparisons. Her separate ordinary-Perl
checks covered 64 paths across depths 1-32 and finite cyclic-graph traversals.
The path-work bound excludes final-key interning, allocation and unwind; the
generic body theorem is over HashScopes edits. She made no development edits.

`HashAllocation` removes preallocated temporary cells and absent-assignment
no-ops from the extended ordinary-entry kernel. It preserves bounds for base,
raw radix entries, saved frames and explicit captured scalar roots across all
modeled commands. Local entry/absent assignment allocate once; existing-cell
assignment preserves identity, even for undef; delete/leave never reuse IDs.
The shared-supply pool preserves every task's bounds under arbitrary finite
interleavings. A computed example exits an earlier task while a later task is
still localized and keeps their fresh temporary cells distinct. Probe 121
independently compares existing undef, deletion/reinsertion, captured cells,
absent-localized undef and escaped writes. See LEXICAL-HASH for exact scope.
Existing-only capture, void delete, invalid Entry.object and abstract atomic
command assumptions remain explicit. No finite-handle/GC or parallel allocator
implementation is proved. General source/path elaboration remains open.
Astra-high independently accepted this allocation checkpoint after reproducing
all 196 audited proofs, 25 live probes and fifteen model comparisons. The
checked intermediate two-task state confirms exit order 0 then 1, with task 1
still localized after task 0 exits. No development work was delegated.

The current lexical-hash increment uses target-only restoration frames over
the actual radix tree. Frames save the raw prior override, preserving the
distinction between inheritance, deletion and explicit cells. `Views.erase`
prunes newly empty nodes, with lookup and path-cost laws. `HashScopes` proves
restoration after arbitrary finite modeled edits, preservation of unrelated
current entries/current heap, nested same-key restoration and future-base
lookup. A shared-heap runtime proves arbitrary peer operations retain this
task's scope; shared referenced values are intentionally not isolated.
Probe 120 and four closed examples cover old array mutation, escaped temporary
cells across same-key deletion/reinsertion, unrelated edits/new insertion,
nested unwinding and later assignment. A checked counterexample rejects
restoring the whole old root, which would lose the unrelated insertion.
The original focused example's old-root selection remains valid only for its
unmodified view. See LEXICAL-HASH for the stronger current construction and
explicit remaining command/allocation/encoding limits.
Astra-high accepted the increment and reproduced all 158 audited proofs,
24 live probes and fourteen comparisons, without development edits. The task
pool update is a function-valued specification, not a proved constant-time
lookup/dispatch implementation; selector/path costs remain separate.

The user emphasized the lexical hash case: `my %foo=(bar=>[1,2,3]);`
followed by `local $foo{bar}={a=>"b"}`. `AggregateViews` now represents the
hash identity, scalar entry cell and typed referent identities separately.
The actual radix lookup/point update and retained selector keep array-ref
and hash-ref views of the same hash alive across arbitrary selector sequences.
The nested `a` access and old array reference remain valid; restoring the saved
view reads arbitrary current array contents. Probe 119 independently matches
the sequential model projections. See LEXICAL-HASH for costs and limitations,
including the deliberately two-place encoding and preinitialized cells.
Astra-high accepted the focused feasibility construction and reproduced the
133-theorem audit, 23 live probes and thirteen model comparisons. Her renderer
review led to deriving the saved array identity from the pre-localization
lookup and the restored view from the continuation's cleanup root. No dev
work was delegated to the reviewer.

The explicit protocol now derives restoration directly from `localize`.
`Localization` proves an exact trace characterization in both directions:
failed preparation arms no cleanup for this entry; successful preparation
captures absence or the fetched value; installation failure skips the body
but still restores; successful installation runs an arbitrary body followed
by saved restoration. Generic `after` laws split/rejoin body and handler
histories, allowing nested scopes and repeated request payloads. The public
suspended-run theorem applies to the actual trace, not a supplied cleanup list.
Independent probe 118 crosses present/absent entries with failures before/after
both installation and restoration, matching all eight model outputs and
retained-mutation states. The restoration error wins in all eight cases.
Astra-high accepted this checkpoint, reproducing all 126 audited proofs,
22 live probes and twelve model comparisons. Her independent recapture
matched every stored evidence row. She made no development edits.

Arbitrary Perl source elaboration and general reentrant provider execution
still need refinement. Administrative suspension is
modeled inside callbacks; cancellation delivery there needs an explicit policy
and proof. The scalar whole-task cancellation rule cannot replace an active
callback frame indiscriminately.

Structural arrays, other magic providers, inter-task binding conflicts and
generator dynamic-parent/abandonment rules remain open. Generic place/provider
interfaces do not establish every magical variable or external singleton's
virtualization. The result is a strengthening conditional feasibility argument,
not a complete full-Perl/async-local theorem. Continue on this branch; keep
ruperl paused and avoid interpreter implementation internals.
