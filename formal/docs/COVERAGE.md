# Full-scope `local` audit

The target is ordinary pure Perl. Public language manuals and independently
run Perl 5.44.0 programs are evidence; no interpreter implementation was read.
The runtime architecture is free to differ from existing C machinery. New
async/generator sharing and cancellation rules are not inferred from Perl's
sequential behavior.

| Target or obligation | Independent evidence | Current checked coverage / remaining work |
|---|---|---|
| Package scalar, nesting, called subroutine visibility | 001, 002 | Scalar kernel and universal binding/call laws; no source elaborator |
| Old scalar reference, escaped temporary, alias mutation | 001, 003 | Checked scalar steps and store-preserving restoration |
| Initializer order and effects | 004 | Explicit elaboration agrees with observation; initializer evaluation/await is not modeled |
| Any nested ordinary hash element through container aliases | 101, 113 | Canonical object+key model and one-local finite-edit refinement; general path evaluation not modeled |
| Lexical hash element switches array-ref to hash-ref | 119 | Concrete radix views and typed aggregate identities; both task views survive arbitrary selector switching; full source elaboration remains open |
| Nested lexical element, delete/reinsert and unrelated edits | 120 | Concrete raw-override restoration frames; nested same-place laws for arbitrary modeled edits; peer operations preserve suspended scope, not shared values; preallocated cells and explicit insertion commands |
| Fresh local cells, absent assignment, present undef and escaped captures | 121 | Allocation/root bounds preserved by arbitrary finite commands and interleavings with shared supply; existing-cell capture only, void-context delete and explicit invalid-object-entry boundary |
| Deep existing hash path and ancestor rebinding | 122 | Arbitrary parent-depth resolver and captured-target restoration, allocation bounds and conditional path-work bound; array hops, autovivification and RHS order remain open |
| Mixed hash/array path and topology change | 123 | Current array-shape traversal to a captured hash target; allocation roots include shape handles; generic core-edit and shape-preservation laws plus a concrete unshift example |
| Array-entry local, growth and escaped old/temporary cells | 124 | Dense in-range provider with fresh cells, captured array/signed selector, current-shape restoration and saved roots; ordinary command-set pool safety is in UnifiedPool; holes/extension and efficient sequence remain open |
| Alternating hash/array unwind and catch retaining outer scope | 125 | One tagged stack with actual successful prefix/pending suffix; depth operation, pause/resume and bounds; source catch elaboration and effectful callbacks remain open |
| Shared allocation with suspended hash/array frames | Lean async constructions | Global root bound and old-cell value preservation under arbitrary modeled interleavings; exclusive saved-array-frame witness and out-of-order task exit; not a built-in Perl async oracle |
| Effectful callbacks interleaved with ordinary cleanup | 126 | Actual context handoff/observations, failed callback mutations, older cleanup and last error; prepared mixed frames, no source arming/reentrancy or active-root pool proof |
| Save/arm/install and identical older restoration | 127 | Atomic protected arm before installation, rejected prep/no frame, failed install/body skip, actual handoff and inferred first scope completion; older outcome may differ; general source/reentrancy/root bounds remain open |
| Reentrant callbacks with ordinary locals | 128 | Actual ordinary entry, nested call boundaries, identity-sensitive stack history and catch/rethrow; suspension after mutation, escaped temporary and older cleanup; tied-local declarations and callback root safety remain open |
| Deletion, replacement and preexisting/absent keys | 101, 102 | Entry/tombstone and saved-binding refinement; no blanket promise for all version-sensitive absence cases |
| Existing array element after shift/growth; negative selector rebasing | 103, 114 | Generic in-range restore/other-position laws and checked examples; out-of-range extension/absence remains unsupported |
| Whole array and preexisting array reference | 104 | Observation only; container identity/version refinement remains open |
| Hash slice and scalar/list RHS context | 109 | Observation only; member evaluation order, partial failure and batch cleanup remain open |
| Whole hashes and array slices | Public manual, not separately probed | No checked provider or observation claim for those subcases yet |
| Conditional/symbolic lvalues and prohibited hard-ref forms | 110 plus public manual | Restrictions observed; no general lvalue evaluator |
| Whole glob vs selected-slot aliasing | 105 | Place vocabulary only; symbol/slot identity and lookup-cache refinement remain open |
| Magical special variables and magic retention/stripping | 106, 112 plus public manual | Observations only; each provider must preserve its own effects and rejection behavior |
| Full-method tied hash element callbacks | 107, 115-118 | Exact explicit-protocol trace characterization; restoration derived from localize, nested failures and actual-trace adequacy across suspension; arbitrary Perl callback elaboration remains open |
| Tied scalar callbacks and missing-method fallbacks | 108 plus public manual | Observable replay obstruction and versioned scalar evidence; no general scalar/fallback refinement |
| Whole tied aggregate caveats | Public perlsub/perltie warning | Not specified as a generic working localizer; investigate version/dialect before promising behavior |
| Child process environment | 111 | Observation only; task-specific environment construction vs shared process environment needs a contract |
| Await/yield/resume with retained locals | Lean examples | Checked candidate async semantics; ordinary Perl has no built-in async oracle here |
| Exception/cancel restoration | 003 plus Lean | Normal/exception binding laws; cancellation delivers whole-task unwind only, not catch/finally/DESTROY |
| Generator resume under another caller, close/drop | User requirement | Captured vs rebased dynamic parent and abandonment cleanup remain explicit open obligations |
| Callback-only captures across shared allocation | Lean `CallbackPool` | Declared-root contracts, first-order return environment as sole root, current-heap resume and stale-snapshot counterexample; general reentrant descriptors and GC remain open |
| Deterministic local destruction and weak references | 129-130 | Bounded direct-reference owner ledger and exact fixture comparisons; saved ownership, alias multiplicity, destruction after restoration, weak visibility/clearing; no arbitrary destructor execution or callback/cell ownership integration |
| Localization of a weak-valued scalar | 131, 135 | Tagged saved values remain weak; retirement observations refine eager clearing; same-target destructor sees restored weak then expired value; unaliased value slice, no writable saved-cell refinement |
| Topic and argument aliases | 132-133 | Observation only: loop/map/grep topics, repeated caller aliases, local argument redirection and whole-array alias breaking; see ALIASES |
| Writable saved cells and scalar aliases versus value copies | 134, 136 | Stable-cell contents, actual captured accesses, two-way holder/occupancy invariant, owner-count laws and compared final-state coherence; no full source/task/callback graph refinement |
| Shared scalar-cell and value ownership | Lean `CellPool` constructions | Current shared cells/registry, exact global snapshot counts, read-only peer summaries, global topology and remaining-owner liveness; no native parallel counters or aggregate/callback ownership composition |
| Incremental scalar ownership accounting | Lean `OwnershipCounters` / `CounterRelease` / `CounterAcquire` / `CounterScopes` | All eight bounded scalar commands use radix counts without owner enumeration; mixed finite-run reference projection, exact caches/coherence, live/expired weak copying, writes and restoration-before-release; aggregate/callback ownership, source authority, total latency and native synchronization remain open |
| Element view and lifetime integration | Lean `ElementOwners` | Fixed two-place view/ledger identity, saved inherited roots, finite-schedule exact counters/coherence, old aliases and unrelated edits; metadata alone does not retain cells; combined hash/array ownership, arbitrary hash size and callbacks remain open |
| Array shape and lifetime integration | 137 plus Lean `ArrayOwners` | Signed current-shape restoration releases the actual displaced cell; shape/frame occurrence ledger, fresh entry/push and void shift, weak and peer alias witnesses, finite-schedule invariants; one fixed array, no general container teardown, holes/extension, mixed typed heap or native sequence bound |
| Mixed hash/array capture with ownership | 138 plus Lean `MixedOwners` | Current typed parent reads, captured final ARRAY/selector, one stack, proof-only root projection, finite-schedule ownership and actual leave postcondition; ancestor rebind, escaped temporary and peer views; fixed retained catalog, no container teardown |
| Container lifetime without external strong aliases | 139, 140 | Bounded actual root/hash-bar cascade to frame-only retention, restored-cell destructor observation (139), dedicated text-arena safety and liveness, hash-alias/self-assignment/snapshot controls (140); retained replacements, unaliased bar cell, no general mixed task-view graph join |
| Escaped parent-entry scalar cell | 141, 142 | Alias-aware successor: hash membership versus occupied cell, captured IDs, exact holder/target/hash counts, direct saved-cell reads, both cleanup orders and duplicate aliases; read-only singleton contents, no general writable/source/task graph join |
| Writable escaped parent cell and copied referent values | 143-145 | Acquire/publication/release ordering, independent value-copy owners, preserved captured local target, copy-held restoration, reinstallation/self-assignment and immediate sole-owner overwrite destruction; generic finite ownership/liveness laws, retained replacement, no broader graph/callback/native-race refinement |
| Shared task views and target-owned child inventories | 146 plus Lean two-task constructions | Actual shared text cells, private shape/frame selections, once-per-view child holders, finite-schedule exact counts/occupancy/liveness, order-sensitive selected-view finalization and escaping element cells; explicit initial copies plus authorized fresh admission/weak reacquisition and active frame-only upgrades; no general parent/mixed graph lift or native storage bound |
| Shared parent scalar across task views | 147 plus Lean shared-parent constructions | Actual one-value parent storage, cell-holder versus referent-owner separation, caller-relative dereference, active frame-only copy, final-cell/task release and finite-schedule preservation; fixed strong content, no writable/hash/mixed-graph lift |
| Writable shared parent with task-local views | 148 plus Lean writable-parent constructions | Plain occupancy, immediate overwrite destruction, frame-only retention/restoration, actual-value reinstallation, two-register same-cell assignment and finite-schedule ownership; no different object/weak RHS/hash cascade/mixed-frame/native-race lift |
| Joined mixed cleanup after saved-parent mutation | 149 plus Lean MixedLifetime | Actual cell identities and target holds in one heap/stack; intermediate and final ownership, captured target despite now-text parent, restored selection retained for final observation; universal full ownership preservation for successful finite schedules; no structural-edit/arbitrary-graph lift yet |
| Efficient selector and sparse views | Lean Switching, Views, Materialization; retained-view native experiment | Checked RAM/path bounds and materialization lower bound; 54 native selector configs and 18 memory sweeps, not scheduler throughput or backend refinement |
| Current async finalizer and peer-pop kernel | Lean MultiTargetCurrentCallback, MultiTargetPeerPopValidity, MultiTargetAsyncProgram | all seven Valid preserved for successful supported steps/finite schedules/prefixes; all running default callbacks and admitted peer pops are total; TWO tasks/targets, plain canonical children, no general source/guest-command or arbitrary destructor lift |
| Native overlapping finalizers and worker migration | two_target_rendezvous.rs; five tests and two failing guard mutants | Worker-resolved private/shared reads on one serialized VM, current frontier, exact child return, raw weak release, selected guest-pop preflight and COW byte mutation; no Lean backend, general parallel weak-upgrade or throughput claim |

All 69 committed probes have exact source/executable digests, stdout/stderr
bytes and status in evidence/perl-5.44.0.json. The 53 executable Lean comparisons
are separately enumerated by the oracle checker; neither count is a number of
fully formalized Perl target classes. Earlier component rows retain their own
restricted scope. The new joined kernel does not silently discharge the full
provider/source or native concurrency obligations of those components.

## Scope comes from the language, not an arbitrary list of builtins

The manual describes `local` as an lvalue modifier, not merely a declaration.
Targets include package variables, aggregate elements and slices, certain
conditional/symbolic lvalues, and symbol-table entries. Localizing an element
restores the saved entry by its captured container/selector, which can recreate
an element or extend an array after structural edits. Preserving scalar values
alone is therefore insufficient.

Special variables retain effects associated with their magic, with documented
exceptions and read-only restrictions. User-defined ties can expose FETCH,
STORE, EXISTS and DELETE calls. Replaying those on scheduler switches can add
output or other effects that do not belong to the Perl computation.

The recorded tied-scalar case also shows why a plain-cell law cannot be
silently generalized: reading through a pre-local tied reference can affect
which value the version restores. That is a versioned observation, not a
universal rule chosen for the new core. Whole tied aggregates are explicitly
qualified by the standard documentation.

## Provider refinement checklist

For each family, formalize:

1. How lvalue evaluation captures a canonical target and supplies RHS context.
2. What entry records: identity, existence, attributes/magic and restoration key.
3. Which aliases follow the current view and which retain an old direct target.
4. How assignment, deletion, resizing, iteration and parent rebinding interact.
5. What callbacks/effects occur on entry, access, successful exit and failure.
6. What may suspend, and which pending action survives suspension exactly once.
7. What concurrent base changes are visible or conflict with restoration.
8. What work is charged to lookup/localization/unwind rather than switching.

A generic provider parameter is a useful interface, but its laws are proof
obligations. Adding a `special` or `arrayElement` constructor is not evidence
that the corresponding provider meets them.

## Public sources

- [Perl 5.44 perlsub: temporary values](https://perldoc.perl.org/5.44.0/perlsub#Temporary-Values-via-local())
- [Perl 5.44 perlfunc: local](https://perldoc.perl.org/5.44.0/functions/local)
- [Perl 5.44 perltie](https://perldoc.perl.org/5.44.0/perltie)
- [Perl 5.44 perlvar](https://perldoc.perl.org/5.44.0/perlvar)

The installed public POD for these versions was read as language documentation.
It was not followed into runtime source or XS internals.

Structural probe 151 and finalizer probe 152 both have executable Lean
comparisons in Main.lean. Probe 151 rejects stale owning array bases and discarded
pushes and observes positive restoration with holes. Probe 152 distinguishes
invocation argument-cell and value-rescue lifetimes, including readonly behavior.
Probe 153 itself remains observation-only through END. Bounded underflow cases
162, 164 and 165 have separate executable comparisons for length thresholds,
post-exit scalar writes and older-scope restoration. These do not establish a
general negative-array provider or global teardown policy. See STRUCTURAL-PLAN,
FINALIZATION-PLAN and DESIGN-FRAMEWORK for the exact integration boundaries.
