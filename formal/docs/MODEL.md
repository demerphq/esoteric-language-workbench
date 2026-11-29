# What the model can establish

The question is whether ordinary Perl's **full family of `local` operations**
can coexist with frequent suspension, without scanning or copying a potentially
huge global object graph on every switch. A plain task-local stash is insufficient:
`local $root->{child}[3]{key}` can affect an object reached through many aliases.

The current result is a checked architectural construction and a defined
compatibility frontier. It is not a complete formal semantics of Perl, nor a
proof that every target-specific localizer has already been implemented.

## The distinction that makes a cheap switch possible

Separate a **binding** from the **cell or object it selects**. A continuation
holds its current binding view, control state and pending restoration actions.
The shared store holds cell contents and object identities. Selecting another
already-live continuation does not require installing its view into every
global variable or container entry.

A candidate runtime state is:

```
shared store + retained continuation pool + selected continuation + effect trace
continuation = control + binding-view root + cleanup stack + other execution state
place = package/glob slot OR (container identity, element selector) OR special provider
```

Canonical places are essential. Two aliases to the same hash must consult the
same `(hash identity, key)` in the current view. An already captured reference
to an element, however, identifies its old scalar cell directly. Rebinding the
source path later does not retarget a pending restoration.

The model keeps these access paths different. This avoids both wrong extremes:
copying the entire reachable object graph and pretending that changing only
name lookup in the package stash covers element localization.

## Checked results

| Module | What Lean checks | Important boundary |
|---|---|---|
| `Model`, `Laws` | Plain package-scalar operational steps; calls, aliases, suspend/resume, whole-task unwind, interleaving and write footprints | No source parser, catch handler or general lvalue evaluator |
| `Allocation` | Binding/root allocation bounds; next-cell freshness relative to existing bindings; preservation on local entry | Not a complete heap type system or a proved invariant for all future Perl operations |
| `Places` | Container aliases select the same localized entry; deletion tombstones; direct old-element references; restoration with current store contents | Place variants alone do not establish each provider's behavior |
| `HashLocal` | One ordinary localized entry refines sequential entry updates/restoration for arbitrary finite edits, including delete/replacement and unrelated edits; path rebinding does not retarget restoration | No tied callbacks, array shape changes, nested-local proof or concurrent external rebinding |
| `ArrayLocal` | Existing-element restoration uses a saved selector against current shape; updates preserve other positions; positive shift and negative growth examples | Out-of-range/extension cases return `none`; no claim that a hash-style fixed-index overlay suffices |
| `Views` | Concrete persistent radix get/put, unaffected-key preservation and key-path bounds; total path construction for K localizations | Canonical-place interning and bounded collision-free keys are separate obligations |
| `Switching` | Any finite selector-switch sequence preserves all retained views, code and cleanup roots and adds no provider events | Continuations are already heap-resident and retained; no final-owner teardown at switch |
| `Materialization` | N independent differing singleton slots require at least N slot writes to install; replayed observable callbacks cannot be silent | A lower bound for that representation, not impossibility of async `local` |
| `Callbacks` | Arbitrary finite administrative suspension preserves full machine state and effects; terminating actual traces satisfy the request/completion protocol | Deterministic explicit provider state/input; no arbitrary-source elaboration or cancellation delivery inside callbacks |
| `TiedHash` | Full-method entry save/install/restore, nested cleanup composition; actual terminating cleanup traces preserve request order and final error across suspension | One provider family, not arbitrary magic or concurrent shared-state refinement; see CALLBACKS |
| `Localization` | Exact preparation/install/body/restoration trace characterization of the explicit tied-hash protocol, lifted to actual suspended executions | Does not start with a supplied cleanup list; still not arbitrary Perl source elaboration or reentrant-provider refinement |
| `AggregateViews` | Lexical hash element changes array-ref to hash-ref through concrete radix views; arbitrary selector switching retains both incompatible views of the same hash, aliases and saved root | Explicitly elaborated typed-aggregate case; two-place example encoding, no general interner or full container primitive implementation; see LEXICAL-HASH |
| `HashScopes`, `HashScopeExamples` | Concrete point restoration of raw overrides; arbitrary finite modeled edits, nested same-place scopes, unrelated-entry preservation, future-base lookup and peer scope isolation | Explicit preallocated cells/commands; no autovivification, exception integration or shared-value isolation; see LEXICAL-HASH |
| `HashAllocation`, `AllocationExamples` | Fresh local cells and absent-entry assignment; bounded base/view/frame/captured roots, old-cell preservation, finite command invariants and global freshness under arbitrary task interleavings | Shared natural-ID supply with abstract atomic commands; no finite-handle/GC/parallel implementation proof, arbitrary reachability or absent-entry reference capture |
| `HashPaths`, `PathExamples` | Arbitrary-depth existing hash-reference paths capture canonical targets; allocation preservation, parent rebinding/restoration and depth/key-width traversal bound | No mixed array hops, autovivification, magic or source-level RHS order; RHS value already computed |
| `MixedPaths`, `MixedExamples` | Tagged hash/array parent traversal through current shapes; hash target capture, array-root allocation bounds and hash exit preserving arbitrary current array shape | Dense cell-handle lists; no fast indexing, general autovivification or peer-array pool invariant; see MIXED-ARRAYS |
| `ArrayScopes`, `ArrayScopeExamples` | Fresh local array cells; captured array/signed selector; current-shape restoration and saved/captured allocation roots; escaped-reference comparison | Existing/in-range dense cases, fixed-base explicit shape overrides; no sparse-retention/future-base guarantee or heterogeneous unwind proof |
| `UnifiedScopes`, `UnifiedExamples` | One tagged ordinary hash/array cleanup stack, actual prefix/pending suffix, depth-boundary and blocked behavior, current-heap/allocation preservation and arbitrary pause/resume erasure | Requires empty legacy stack/stable encoding; pure providers only, no callback/source handler integration; ordinary shared-pool safety is in UnifiedPool; see UNWIND |
| `UnifiedPool`, `UnifiedPoolExamples` | Shared frontier and every task's hash/array/frame/captured roots survive arbitrary command interleavings; fresh writes preserve all older cell values, including a frame-only peer root | Fixed bases/encoding, atomic commands, natural IDs and specification maps; no native parallel allocator/GC, spawn policy or callback integration; see POOL |
| `EffectfulUnwind`, `EffectfulExamples` | Prepared ordinary/callback stack, actual post-state handoff, dispatch/completion occurrence law, last callback failure and full-state suspension; concrete tied callbacks observe/mutate ordinary scopes | Source arming, reentrant locals and active-code/backend root bounds/pool integration remain open; hygiene is a separate checked contract; see EFFECTFUL-UNWIND |
| `TiedEntry`, `TiedEntryExamples` | Explicit save/arm/install/body protocol pushes one protected mixed frame before STORE dispatch; actual state handoff and inferred first-cleanup completion refine the earlier tied-local protocol | One full-method tied object and lifted body; completion-trace refinement, not whole-interpreter heap/effect equivalence; general source/reentrancy/root/pool contracts remain open; see ENTRY |
| `Reentrant`, `ReentrantExamples` | Callback interpreter creates ordinary locals, invokes nested callbacks and restores before caller catch/rethrow; exact stack history/counts preserved by outer engine; mutation-prefix and suspension examples | Locals extend to callback/call-return boundary; prepared outer scopes, no tied-local declarations, cancellation or callback-root/pool safety; see REENTRANCY |
| `CallbackPool`, `CallbackPoolExamples` | Contracted effectful cleanup over current shared heap/frontier; all declared roots survive interleaving, old-cell footprints, first-order continuation-only root, actual resumed read and stale-snapshot counterexample | Higher-order descriptor completeness and reentrant interpreter contract remain open; no collector, object reachability or native concurrency/cost proof; see CALLBACK-ROOTS |
| `Lifetime`, `LifetimeExamples` | Direct strong-reference value owner counts, saved-owner transfers, escaped aliases, weak copies and last weakening; exact lifetime fixtures, administrative migration neutrality | No scalar-cell ownership graph, arbitrary destructor code, resurrection, global/concurrent teardown or integrated async lifetime invariant; see LIFETIME |
| `WeakSlots`, `WeakSlotExamples`, `WeakRegistry` | Tagged saved weak values and count-only strong-ledger embedding; generation retirement refines eager clearing for arbitrary frame lists; radix lookup/retirement path bounds and delayed-retirement safety | Raw-value slice, fresh-generation allocator and valid strong IDs assumed; no writable saved-cell alias, concurrent weak promotion or global async ownership theorem; see WEAK-SLOTS and ALIASES |
| `CellOwners`, `CellOwnerExamples` | Stable cells with tagged contents; duplicate cell holders versus copied values; no dangling holders/orphan cells after actual operations and finite runs; captured saved-cell edits and destruction fixtures | Topology invariant only, admitted object values and linear list specification; no general object graph, source alias elaboration or multi-task/callback lifetime invariant; see CELL-OWNERS |
| `CellPool`, `CellPoolExamples` | Finite shared scalar-cell pool, exact global owner counts, read-only peer holdings, step/interleaving coherence and remaining-owner liveness; two-task final context/weak read plus defective-summary counterexample | Input object validity, native synchronization/incremental count costs, aggregate and callback ownership remain open; cross-task destructor context is proposed policy; see CELL-POOL |
| `OwnershipCounters`, `CounterRelease`, `CounterReleaseExamples` | Concrete radix holder/object counters; source-derived capture/value releases and arbitrary finite release schedules refine reference success/failure and preserve exact counters/coherence; both release orders and underflow controls | Bootstrap scans once; acquisition, writes and local entry/exit not optimized; radix-path bounds exclude cell/event/task/registry and native costs; no graph/callback composition; see COUNTERS |
| `CounterAcquire`, `CounterAcquireExamples` | Capture/copy use incremental counters, copy consults shared current weak liveness; mixed finite acquire/release schedules refine full reference result with exact counters/coherence; duplicate alias, weak-before/after-retirement and missing/tombstone/undef controls | Already admitted cell identities; no native weak-upgrade protocol, strong-generation validity, incremental writes/scope entry/exit or aggregate/callback ownership; see COUNTERS |
| `CounterScopes`, `CounterScopeExamples` | All eight bounded scalar commands use maintained counters; write/entry/exit deltas, complete finite-schedule reference projection and exact caches/coherence; no entry-holder collision, positive-count liveness, same-object writes and restored weak/peer-temporary examples | Raw evaluated/admitted values, one current scalar binding per task; no aggregate/callback graph ownership, arbitrary destructor execution, source evaluator or native races; cell/event costs remain list-backed; see COUNTERS |
| `ElementOwners`, `ElementOwnerExamples` | Two admitted radix entries per task have an exact logical ledger of current and saved cells; localization/point restore/structural rebind and restricted scalar steps preserve alignment, exact counters and coherence for finite successful schedules; old aliases, unrelated edits, escaped temporaries, frame-only roots and unpinned base metadata | Fixed two-place/task domain and nonowning base metadata; identity bridge only to older entry model, no full payload/provider bisimulation, array shapes/mixed paths, arbitrary destructor reads or native storage costs; see ELEMENT-OWNERS |
| `ArrayOwners`, `ArrayOwnerExamples` | Actual dense radix shapes and signed selectors join counter ownership; frame/position occurrence balance, current displaced-cell release, entry/push/void shift and finite-schedule invariants; native probe 137 agrees on positive/negative rebase destruction | One retained admitted array container per fixed task; shapes/ledgers are lists, no holes/out-of-range restoration, shared mixed typed heap/cleanup stack, arbitrary destructors or native race/sequence bounds; see ARRAY-OWNERS |
| `OwnerProjection`, `MixedOwners`, `MixedOwnerExamples` | Whole-result projection commutation; actual shared parent-cell/kind/full-handle lookup, one tagged stack and captured target, finite-schedule projected ownership/retention and successful array-leave postcondition; probe 138 and peer witnesses | Three ARRAY/two HASH catalog with protected strong aliases and prior live bits, no frame-only container retention/teardown (139), general allocator, source evaluation, callback interpreter or native performance bound; see MIXED-OWNERS |
| `TargetLifetime`, `TargetLifetimeExamples` | Finite lifecycle target-counter preservation; frame-only retention after last-parent loss, actual restored-element destructor observation, weak retirement and child detachment; separate projection of 139 and nested/surviving-parent controls | One text array, explicit last-parent removal, guarded unaliased reclamation; not joined to old-parent hash teardown, mixed task views or object-valued children; see TARGET-LIFETIME |
| `TargetTopology`, `ParentRelease`, `ParentReleaseExamples` | Finite-run dedicated text-arena occupancy and target liveness; actual root overwrite and strong bar-edge teardown, exact hash counts, separate parent-bit/stored-edge agreement; 139 visible destruction and 140 liveness/path snapshot comparisons | One old unaliased bar cell and retained replacements; no escaped bar-cell alias (141), arbitrary graphs, mixed task-view composition or native synchronization; see PARENT-RELEASE |
| `HolderDetach`, `CellDetachBridge`, `AliasedParent`, `AliasedParentExamples` | Shared final-holder detachment with whole scalar-kernel Option equality; finite-run hash count, cell count/occupancy and target ownership/liveness; actual saved-cell reads and both release orders, 139-142 comparisons; full reference-state projection for eight Boolean alias-free scenarios | Singleton read-only bar cell, retained replacements, no general ID allocator, writable escaped contents, arbitrary task graphs or universal alias-free refinement; see BAR-CELL-ALIASES |
| `TargetCopies`, `CapturedWrites`, `CapturedWriteExamples` | Real copied-value owners, acquire-before-publish-before-release writes through actual captures, reinstallation from copies, weak RHS normalization; finite extended-program hash/cell/target counts and target topology/liveness; 143-145 comparisons | One tracked text array and singleton cell, retained replacement ARRAY, no arbitrary graphs, mixed task views, callback observation of new bar/weak state, native races or allocator; see WRITABLE-ALIASES |
| `TextArena`, `ViewLifetime`, `ViewLifetimeExamples` | Shared text arena/cell counters and one target registry; finite schedules preserve active-view child inventories, real incoming/frame owners, occupancy and liveness; selected-view finalization, peer/saved/escaped-cell payload preservation and 146 comparison | Explicit initial strong-value copies, no dynamic parent-cell admission, general mixed graph, native map/reclamation bound or callbacks; async finalizer-view choice is a proposed policy; see VIEW-LIFETIME |
| `ViewAdmission`, `ViewAdmissionExamples` | Authorized dynamic fresh admission from actual unlocalized donor registers; generic success/provenance, exact owner/holder deltas and recipient/peer preservation; weak fresh admission and active frame-only upgrade; finite schedules compose with view lifetime | One text-array target; fresh re-admission discards prior edits; shared fixture observer and cross-task authority are explicit inputs; no parent-cell/mixed graph lift, native atomic upgrade, mailbox protocol or cheap startup bound; see VIEW-ADMISSION |
| `ViewFraming`, `SharedParentView`, `SharedParentViewExamples` | Unselected-context preservation; one shared strong scalar slot counted once independently of reader aliases; actual copies admit or strengthen task views; caller-relative parent dereference; final-cell/task release, exact finite-schedule invariants and 147 comparison | One fixed strong parent, text children, indexed tagged aliases; inactive reads unsupported until admission; source inventory has real child roots; no writable/hash cascade, mixed stack, general source/native race refinement; finalizer source choice is explicit async policy; see SHARED-PARENT-VIEW |
| `WritableParentView`, `WritableParentViewExamples` | Occupied plain cell versus absent storage, overwrite-triggered array release, frame-only local retention, actual-copy source reinstallation, same-cell assignment with both registers checked; exact owner separation, finite writable schedules and 148 comparison | One tracked array plus undef/text, existing aliases; no different object, weak RHS, new alias acquisition, hash cascade, mixed frames, assignment hooks, destructor callbacks or native synchronization; donor-local rejection is async policy; see WRITABLE-PARENT-VIEW |
| `MixedLifetime`, `MixedLifetimeLaws`, `MixedLifetimePreservation`, `CellArenaLaws`, `MixedLifetimeRelease`, `MixedLifetimeExamples` | One scalar heap/holder table/target registry, actual saved hash-cell mutation, tagged hash/array frames, two successful pops with complete intermediate ownership checks; universal observer/selection/capture/hash-entry preservation; generic pending-release ownership boundaries and total plain batches; generic selected-restoration final observation, frame projection and 149 comparison | One retained lexical hash/entry, one array/nonstrong children, fixed shapes; no universal joined-command preservation yet, hash teardown, arbitrary graph, structural-edit policy, callbacks or native races; see MIXED-LIFETIME |
| `Examples` | Two overlapping local scopes resume out of global-stack order; normal/exception/cancellation binding behavior; counterexamples | Async cases specify a candidate extension, not behavior observed in a built-in Perl async implementation |

Scalar restoration selects the saved binding against the **current** store. It
does not restore an old store snapshot. A pre-local reference can mutate the
original scalar while another temporary scalar is selected. The mutation
survives unwind, and a reference to the temporary can survive the scope too.

Freshness requires an allocation invariant. A total name-to-location function
alone does not guarantee that `memory.next` is unused. The scalar theorems
therefore distinguish selecting the next location from its freshness relative
to well-formed active/base/saved/captured binding locations. The fixed base in
this kernel represents provided names; unknown-name creation and namespace
rebinding are not implemented or inferred from that invariant.

## A sparse representation of very different views

Let M be the size of the reachable store, K the number of localization updates,
and W the width of a canonical place key. `Views.lean` contains an actual
immutable radix tree, not just an assumed constant-time dictionary. A get
visits at most W+1 nodes; a put constructs a path of W+1 nodes and reuses
untouched subtrees. Over K bounded-width updates, the path-construction count
is at most K(W+1). M does not occur in those bounds.
Point removal visits at most W+1 nodes and prunes newly empty nodes along the
path. Restoring an inherited binding removes its override rather than installing
a stale cell. A singleton temporary path in an initially empty view leaves no
empty branch chain after removal; no global memory bound follows from this alone.

Two continuations can therefore select very different view roots without
comparing their differences. Scope frames can retain old roots. This shares
binding structure and cell/object identities; it does not claim to snapshot
mutable cell contents. Retained old roots and escaped references still require
real lifetime management.

The tree accepts arbitrary bit-list keys. A fixed-width bound is **conditional**
on a collision-free encoding for the finite set of live places. It is not an
injection from all possible Perl strings and objects into a fixed finite key
space. An interner/handle allocator must enforce uniqueness, lifetime and
overflow rules; finding a container/selector and obtaining its key also costs
work. These obligations are not hidden inside a lookup theorem.

The pure point-update semantics is connected to the radix representation by
`radix_put_implements_entry_redirection`, including queries at different keys.
The hash bridge shows why removing one local view can agree with restoring
only its saved entry while leaving unrelated hash edits intact. This is much
weaker than proving that arbitrary container primitives or magic providers
can all be replaced by a plain point update.

The array model records another required distinction: an access position and
an unwind selector need not remain the same. In the observed negative-index
case, growing the array changes which position `-2` denotes on restoration.
The old temporary entry can remain elsewhere. `ArrayLocal` checks this against
Perl and proves in-range restoration/other-position laws. It rejects cases
requiring extension instead of silently treating them as no-ops. Implementing
array views still requires a sequence/shape provider, beyond the radix slot map.

## Cost accounting

| Operation | Bound or status |
|---|---|
| Select another retained continuation | One selector write in the handle/RAM model; no view traversal or provider callbacks |
| Pure view get / point update | At most W+1 visits / path constructions after key resolution |
| K such updates | At most K(W+1) path constructions; independent of total store M |
| Scope restoration / cancellation / generator close | Actual restoration and callback work must be charged; not claimed O(1) in number of localizers |
| Slice localization | At least proportional to selected members and their effects |
| Aggregate traversal/reindexing, glob/cache work, environment materialization | Separate costs and compatibility obligations |
| Arbitrary tie methods / destructors / IO | No general time bound on user computation |
| GC, queue contention, OS scheduling | Outside the selector cost model; no wall-clock latency guarantee |

The operational kernel's function-valued stores are a mathematical
specification, not a proposed high-performance heap implementation. The
efficient representation theorem concerns the separate concrete radix view
and retained selector construction; it is not a benchmark of that interpreter.

The cost recurrences count fixed-size node/selector operations and are checked
against their recursive algorithms. They are not timings or native allocation
measurements. Deferred reclamation must not secretly traverse the last-owned
continuation during an alleged constant-cost switch.

## Sharing is not the same as a dynamic binding

Structural isolation says another task's steps cannot change this task's saved
continuation or active binding view. Value isolation is stronger and false
without a sharing rule: another task can deliberately hold a reference to a
selected cell and write it. The checked value theorem requires that the other
step's write footprint misses the observed location.

There is another conflict at the binding level for containers. If task A saves
`h{x}` and sleeps, and task B changes that base entry, restoring A's old entry
and revealing B's new entry differ. Ordinary sequential Perl does not specify
a winner for such async interleavings. The hash refinement excludes external
changes to the saved base binding while the local view is active. A full runtime
must define shared binding writes, versioned object views, or a conflict rule;
this is not settled by a persistent-map theorem.

## Where full `local` support still needs work

See COVERAGE for the observed target classes. The core must route **every
relevant access path** through the right view/provider: named access, aggregate
references, element references where appropriate, glob aliases, iteration,
builtins reading magic, and task-specific child-environment construction.
Each provider needs an explicit save, install, access, mutate and restore
contract, including existence/shape and failure effects. Localizing an arbitrary
lvalue is not necessarily equivalent to substituting a scalar cell.

Tie methods are especially useful adversarial tests because they are ordinary
Perl code. A STORE can print, mutate a shared object or throw. Adding STORE
calls at every context switch changes observable behavior. Keeping callbacks
only at semantic entry/access/exit avoids that extra replay, but their state,
aliases and effects still require a faithful provider model. Standard Perl
itself documents qualifications for whole tied aggregates and version-sensitive
element cases. This study records them instead of inventing a universal law.

An unmediated external singleton cannot simultaneously expose two different
values to independent observers. `%ENV`, signal delivery and handle-related
state require a policy: contextual access/virtualization, explicit sharing or
serialization at real operations. That is a boundary of the observation model,
not a proof that ordinary dynamic bindings cannot coexist with suspension.

Cancellation here is **delivery at a safepoint**, followed by whole-task unwind.
Requesting cancellation does not instantly run cleanup. Catch/finally,
destructors and generator abandonment are unproved. The separate callback
machine supports administrative suspension inside callbacks, including after
mutation and before a pending throw; cancellation delivery inside those frames
remains unspecified. A generator resumed by a different caller also needs an explicit
dynamic-parent rule: preserve the captured parent or rebase fallback lookup.
Its own active localizations must not be lost in either design.

## What can presently be concluded

Large differences between views do not by themselves force expensive context
switches. Lean verifies a sparse-view construction and rules out a specific
materialize-on-every-switch alternative. Ordinary scalar and one ordinary
element-restoration family have executable checked models.

It would be premature to claim full Perl compatibility from those results.

Space cannot be independent of arbitrary genuinely different localizations:
their new values and restoration information have to exist somewhere. The
construction shares unchanged structure and charges new view paths to actual
updates. It does not promise constant space for a million unrelated localized
elements; it avoids paying for that million again at each switch.
The next decisive work is target-specific refinement for structural aggregate
operations and effectful magic, plus an explicit inter-task sharing/conflict
contract. The model gives concrete proof obligations and counterexamples for
that work, rather than assuming `local` is impossible or already solved.
