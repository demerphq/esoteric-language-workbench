# Formal study handoff

Branch `codex/perl-formal-semantics` starts directly from workbench `main`
at af8e3a35e199273d47252e1979bbada465e4922e. Ruperl remains paused and unchanged.
The target is ordinary pure Perl, not XPerl. Do not inspect interpreter
implementation internals; use public language contracts and independent probes.

The user's central question is whether full `local` expressiveness can coexist
with efficient async/generator switching, especially arbitrary nested elements
and aliases. A package-stash-only construction does not answer it.

## Verified checkpoint

The current review starts in DESIGN-FRAMEWORK. Lean 4.36.0 checks 2,394 named
declarations in the strict 621-job build. The complete axiom audit accepts only
propext/Quot.sound. All 69 live ordinary-Perl 5.44.0 probes and 53 executable
comparisons pass. The review is build/perl-local-async.html.

The actual two-target/two-task current-heap kernel now preserves all seven Valid
fields through successful start/tick/request/peerPop/reply/guardedresume steps
and arbitrary successful finite supported programs/prefixes. Every admitted
running capsule can tick. All three finish cases and all peer-pop ownership /
raw-payload cases are derived from original sources, including genuine child
entry with exact saved peer return. Empty views reject; holes succeed.

The independent native overlap has five warnings-denied tests and two failing
protocol mutants. Real workers transport heap-free authority over one current
serialized VM, observe private locals/shared writes through their selected view,
and preserve ticket 0/PC 1 while frontier advances to 2. COW shared mutation and
unique-allocation reuse are checked. Astra-high accepted these checkpoints.

The scoped design-framework finish criterion is met. Astra-high reviewed the
architecture, proof composition, provider coverage, native protocol controls
and cost boundaries. Its final evidence and handoff corrections are included.
No additional proof or runtime milestone is required for this deliverable.

This is a design framework, not full Perl/provider or native parallel-memory
refinement. Ruperl stays paused. DESIGN-FRAMEWORK lists the implementation gates
and cost boundaries. The detailed chronology below preserves narrower earlier
milestones; their old next-work statements do not override this handoff.

## Earlier checked milestones

SV1 now has a checked two-task execution on one current shared runtime:
private structural views, shared saved-cell mutation, moved temporary survival
and actual last-releaser callback attribution. Sixteen concrete checkpoints
have exact ownership; generic laws cover context framing, pure switching and
text allocation/plain writes. This is a proposed visibility policy, not a
default language decision or a general pool cleanup theorem. See
STRUCTURAL-VIEW-POLICY. Next generalize focused cleanup over actual ambient
peer-root occurrences, retaining the existing single-task specialization.
That lift now checks for generic runtime size: actual default cleanup preserves
the releasing task, monotone arena and reduced child roles. A protected drain
recomposes full two-task ReadyPool and global ownership from actual peer
structural roots. Two initial-heap controls distinguish shared scalar holders
from independent strong payloads and derive endpoint readiness through the
generic theorem. Next compose switching and guest publication with this pool
boundary. That composition now checks: successful SV1 guest publication has
total protected cleanup, quiescent selection preserves full ReadyPool, and
finite admitted guest/select programs return quiescent ReadyPool with exact
ownership. The entire ten-action SV1 example derives that endpoint from one
admitted initial heap, without intermediate readiness fixtures. One active
callback record remains an explicit restriction. Next investigate the ordinary
Perl fidelity boundaries153/159 before generalizing graph destruction.

A length-only staging adapter now derives physical-position markers at actual
clear/prefix publication and samples at actual callback entry. It reuses the
same execution and ownership, lifts real driver prefixes and derives total
staged finish. Probe163's nine sparse cases now compare to rendered Lean output.
Only plans produced by publication and reachable transitions carry the length
contract; marker-count alignment alone does not establish arbitrary metadata
correctness. Successful staged finish exposes current length; raw quiescence
alone does not. The three-child159 and independent-owner161 observations,
callback element access and negative-selector retention remain open.

Independent-owner support now acquires from the actual selected strong scalar
into native copied-value registers, preserving full Ready. Successful removal
of a native copied value preserves framed ownership through nonfinal dispatch
or real last-owner callback entry. Full structural copy-drop phase/totality and
the161 delayed-destructor comparison are next; no endpoint fidelity claim is
inferred from ownership alone.
The full successful copy-drop phase and bounded default completion now check,
including actual fresh callback registration and unchanged outer context. The
161 comparison still needs completed-operation length observation at independent
release and separate later-clear observations.
That comparison now passes all24 cases. Mutation, independent release and
subsequent clear report separate actual callback intervals and derive validity
from admitted initial heaps. Delayed release samples the returned callback's
ordinary current context length, with no stale marker. Weak reads resolve the
selected task's actual lexical binding. Probe159's three targets and162's
negative retention remain open.
Probe164 now distinguishes the retained writable scalar from its referent after
lexical exit. The next opt-in observational5.44 provider should transfer that
actual scalar holder to an owning carrier outside the array access context,
preserve older unwind frames and assume survival through END without choosing
a post-END release mechanism. The existing unsupported option remains separate.
That carrier now has checked holder transfer, full validity and total admitted
leave cleanup. All guest exits route through the chosen policy. Probe165's
actual nested entries and older restoration now compare to rendered output,
with retained scalar/referent survival after forgetting the empty access context.
The END observation is a retained-state projection. Probe162 still requires its own composition; no global destruction or
default language-policy choice is claimed.
The finite default callback proof now uses native runtime/root arguments only:
three actual ticks plus the structural adapter's separate fourth handoff.
Existing structural APIs delegate to that core. Post-exit scalar writes can
therefore use real carrier roots without a fabricated array context; their
publication and end-to-end comparison now check below.

An independent single-worker Rust experiment now checks ordinary retained
binding views against a map/stack reference over 6,000 operations, plus four
focused identity/COW/lifetime/storage controls. All five tests pass. The
54-configuration selector sweep touches no instrumented trie nodes; separate
18-configuration memory sweeps expose full private node trees after exhaustive
restoration despite equal bindings. See `NATIVE-VIEWS.md` and the recorded CSVs.
This is native experimental evidence, not an additional Lean refinement or a
threaded/Perl-destructor implementation.

Astra-high accepted the writable-parent milestone and independently reproduced
all four probe 148 cases. Her two-register assignment review led to checking
source and destination alias loads separately, with foreign-register controls.
She also accepted the shared-parent bridge and independently reproduced
probe 147. Her cross-task release-order concern is resolved by indexed removal
with exact prefix/suffix preservation and a nonhead peer-release execution.
List indices still shift and removal traverses its prefix. She also accepted
the bounded dynamic-admission milestone: authorized fresh
views, exact attachment inventories and frame-only active weak upgrade. Her
independent mismatch guard recommendation is now a generic theorem even when
the unrelated handle is live. She also accepted the shared-view milestone and
independently reproduced 146. Her requested global-last frame control verifies
that B's
leave restores `peer` before D(peer), weak expiry and final cleanup. Reversing
release order for divergent views yields actual D(A)/D(B), a proposed async
policy. She previously approved writable copied values, escaped cells, parent
cascades and mixed-view components. Probe 140/141 compare unblessed snapshots;
139 and 142-149 also compare visible array destruction.
The destructor model reads its own selected element only; arbitrary callback
access to the newly published bar or weak state is not proved. Weak retirement
and array-child detachment remain one atomic result without a relative
observable-order law. Source probes use builtin::weaken and actual stored
captured/weak/copied/path identities. SharedParentView now joins one stored
strong parent value to real task views without counting reader aliases as
array owners. Parent-alias dereference uses the caller's active view.
WritableParentView now supports occupied undef/text, actual-copy reinstallation
and same-cell assignment. Different replacement objects, parent-hash teardown
and the general mixed task-view graph remain open. MixedLifetime now joins
one hash entry and array target on one scalar table and tagged stack; actual
saved-cell mutation and both cleanup points have complete checked invariants.
The joined command set still needs universal preservation.
The earlier scalar/view models remain reference components.
No development work was delegated.
Aggregate-view and general callback ownership composition remain open.

## Earlier joined construction milestones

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

`TiedEntry` now saves through actual callbacks and issues one internal atomic
arm operation before installation dispatch. The body/provider cannot access
that primitive or mutate the pending stack. Request/code alignment and actual
completion history establish pending-frame updates. Failed preparation leaves
the older tail untouched; failed installation retains its frame/post-state and
skips the body. Handoff passes actual context, stack and reason to mixed unwind.

The public actual-run corollary derives this scope's first restoration from a
nonempty real cleanup log, even with identical older requests and cookies. It
refines the earlier one-scope protocol through that completion and identifies
the intermediate reason; older cleanup may supersede the error afterward.
This is completion-trace refinement, not a general fixed-provider heap/effect
equivalence or a Perl parser. Probe 127 exercises EXISTS/FETCH failure, install
failure before/after mutation and body throw, plus a pause after arm before STORE.
The existing outer scope is caller-prepared. See ENTRY for scope and contracts.
Reentrant callback bodies now create ordinary hash/array locals and invoke
nested calls through an explicit interpreter adapter. Actual push/pop history,
local obligation counts and outer-engine preservation are checked. Probe 128
compares nested catch/rethrow with older cleanup; suspension after mutation and
unsupported inner array restoration are separate checked witnesses. See
REENTRANCY for its callback-boundary extent and prepared outer-scope limits.
Effectful cleanup now joins `CallbackPool` under explicit backend/request/code
root contracts, fixed bases, monotone frontier and old-cell write footprints.
Actual callback ticks and finite interleavings preserve every declared task
root. A first-order return environment is the only root of a cell after its
array binding is cleared; a peer allocates and resume reads the saved identity
without losing peer data or the frontier. Ordinary-root exclusion includes
actual saved cleanup frames. Stale snapshot commit demonstrably violates root
safety. See CALLBACK-ROOTS for the descriptor, read-mediation and GC limits.
Tied-local declarations inside callbacks and the general reentrant interpreter's
root-contract instantiation remain open.

`Lifetime` adds a bounded direct reference-value owner ledger. Local entry
transfers the saved owner; exit restores before releasing the temporary.
Strong copies count multiplicity; weak slots do not contribute. The last release
records a destructor observation before weak clearing. Probes 129-130 compare
normal/exceptional local cleanup, escaped aliases, saved objects, weak copies
and last-owner weakening. Arbitrary destructor execution, object allocation and
cell/callback ownership integration remain open; see LIFETIME.

`WeakSlots` now saves tagged strong/weak/undef values without strengthening
saved weaks. Retirement changes a shared generation registry rather than walking
frames. Generic observation after retirement equals eager weak clearing across
arbitrary saved lists and tasks. A count-only embedding preserves the preceding
ledger's strong-owner multiplicities. `WeakRegistry` refines retirement through
an injectively keyed radix table, guards against delayed old-generation erasure
and bounds lookup/retirement to one/two key paths. Fresh generation selection,
last-owner detection and concurrent retirement remain separate obligations.
Probes 131 and 135 compare survival, hidden death and same-target destruction
ordering. Writable saved scalar cells remain outside this value slice; see
WEAK-SLOTS and the ALIASES audit.

`CellOwners` now stores tagged contents in stable occupied cells and records
cell IDs in binding/saved/capture holders. Each occupied cell contributes its
content's object ownership once; duplicate handles add none. All modeled
operations and successful finite sequences preserve both directions of the
cell-topology invariant. Generic exit restores current saved-cell contents and
keeps escaped temporary cells. Probes 134/136 read and write through actual
capture lookups, and their final compared states are proved coherent. Object
allocation/strong-generation validity, recursive graphs, arbitrary destructors
and efficient counters remain separate; see CELL-OWNERS.

`CellPool` now composes scalar ownership across a fixed finite task set over
current shared cells/registry. Snapshots count shared cell contents once and
all task-local independent value copies. Peer cell holders and peer values
are read-only ambient summaries; empty local registers cannot consume them.
Actual steps and arbitrary successful finite interleavings preserve global
cell coherence, and a step leaving a positive global strong count preserves
that referent's input liveness bit. Selection changes no snapshots/counts/events.
Two-task branches check surviving peer aliases, cell death before value death,
last-release context and a peer's resumed weak read. Omitting peer values can
pass topology while retiring too early; the negative control is also proved
coherent. Context choice is a candidate async policy. Summaries and counts are
list-backed specification folds, not efficient incremental counters; see CELL-POOL.

`OwnershipCounters` and `CounterRelease` now supply actual radix bookkeeping
for dropping scalar captures and independent copied values. Zero release fails;
last release erases the entry. Bootstrap counts actual holders and value owners
once. Public operation proofs derive count deltas from actual source pops, then
prove complete reference projection and preservation of exact tables. Arbitrary
finite supported schedules preserve coherence and match reference success/failure.
Selection keeps both counter roots. Reversed release order exercises last-cell
and last-object release in one action; duplicates and invalid zero counters have
separate controls. That module leaves acquisition, writes and local entry/exit
to reference preparation. Key-path bounds exclude cell lists, task maps,
registry/event costs, encoding, arithmetic and native races; see COUNTERS.

`CounterAcquire` now adds occupied-cell capture and value copying to that
counter-driven path. Capture changes holder multiplicity only; copying counts
the actual `WeakSlots.copyValue` result against current shared liveness. Mixed
finite schedules preserve exact tables/coherence and project to full reference
success/failure, without rebuilding counters between operations. Live weak
copying before final release retains the object; copying the same occupied weak
cell after retirement pushes `undef` without revival or a second destruction.
Missing cells fail while occupied undef succeeds. No native atomic weak upgrade
or global strong-generation validity is inferred.

`CounterScopes` now completes the incremental implementation of all eight
bounded scalar commands: entry/exit, raw writes, capture/copy, both releases
and output. Entry moves the old holder to saved state and adds one fresh cell;
write installs/acquires before old release; exit restores before releasing the
temporary. Source-derived deltas compose with the earlier release proofs.
Arbitrary finite scalar schedules project to exact reference success/failure
and retain exact tables/coherence. Fresh entry cannot collide with an existing
holder; any positive remaining object counter prevents retirement. Single-
bootstrap fixtures check self-assignment, restored weak destruction, surviving
peer temporaries and same-cell restoration multiplicity. This does not join
aggregate/callback ownership or implement arbitrary destructors. List-backed
cell length/append and event history remain outside radix bookkeeping bounds.

`ElementOwners` now joins two admitted radix entry keys per fixed task to the
scalar pool. An exact ordered ledger accounts for both current bindings and
saved resolved cells; raw base metadata and physical trie nodes add no logical
owners. Localization moves old current ownership into a frame; exit point-
restores against the current root before outgoing release; model structural
rebind releases the prior binding after fresh installation. Restricted scalar
delegates cannot consume ledger heads. Every supported successful finite
schedule preserves Counted+Aligned+Coherent. An identity bridge connects the
admitted encoding to existing AggregateViews.entry; it does not identify both
payload heaps or prove source elaboration.
Single-bootstrap witnesses check prelocal aliases, ordinary in-place assignment,
out-of-order task exit, unrelated edits, peer-held temporaries and actual weak
observer expiry. Saved inherited frames and old aliases retain a hidden base
cell; permanent overriding by every task with no holder allows its destruction
despite unchanged metadata. Costs remain bounded only for the two-head/frame-
tail update and radix primitives, not function-valued task maps, cell lists or
native memory. Array shape/mixed-path ownership and destructor code reading
the restored element remain open; see ELEMENT-OWNERS.

`ArrayOwners` now joins one admitted dense array per task to an exact
shape-plus-saved-cell ledger. Actual radix shape lookup and existing signed
selector/restore operations determine the target. Entry transfers previous
position ownership into its frame and acquires a fresh cell. Tail push adds a
fresh owner; void shift removes the head (empty shape is unchanged). Exit
restores at the current selector and releases the actual displaced cell,
possibly leaving the original temporary elsewhere in the shape. Generic
occurrence balance needs no uniqueness assumption. Every successful supported
step and finite schedule preserves exact counters, alignment and coherence.
Shared generic release/topology and scalar-ledger proofs were factored from
ElementOwners. Probe 137 compares actual native counter execution with Perl
on negative growth, direct positive `[1]` shift and early temporary destruction
under void shift. Actual weak cells and peer-retained aliases are checked.
The fixed array container is retained outside teardown; native sequence costs,
holes/out-of-range restoration and a shared typed mixed-path heap/stack remain
open. See ARRAY-OWNERS.

`OwnerProjection` now lets aggregate bindings and frames stay in native view
structures while their scalar-holder ledger is attached only for proof. Fast
release and restricted scalar steps commute on the full Option result. Mixed
bootstrap counts the projection once; point operations never call roots/erase.
`MixedOwners` uses one shared strong/weak heap, a fixed typed catalog of three
arrays/two hashes, actual radix views and one heterogeneous frame stack. Parent
lookup validates current full handles and kinds; final ARRAY identity/selector
is captured once. Protected strong aliases and prior live bits retain the
catalog through ancestor writes. Successful operations and arbitrary finite
schedules preserve exact projected counts/coherence, empty runtime saved
metadata, protected aliases/live bits and saved hash correspondence. The
successful-array-leave theorem restores the captured selector, preserves other
arrays/hash view and pops one frame, independently of current ancestor contents.
Probe 138 matches native counter execution after a real parent rebind, escaped
temporary/weak observation and nested hash/array cleanup. A two-task construction
checks separate views, out-of-order exit and final peer release. Probe 139
observes that without an explicit external strong alias, the old array
survives until its destructor reads the restored value, and its weak observer
is undef after exit. A frame-owned target is the proposed mechanism, not an
observation of interpreter internals. The pinned catalog does not establish
that frontier. The separate TargetLifetime component now checks exact incremental
target counts across finite runs, restored-cell preservation, actual destructor
lookup before weak retirement and child detachment for one text array. It
rejects outgoing aliases before reclamation and occupied fresh cells before
entry. Closed constructions cover nested holds, a surviving parent, final parent
release without frames and unsupported selectors. TargetTopology now preserves
dedicated text-arena occupancy and shape/registry/owner agreement across finite
successful runs from Valid states. ParentRelease reads actual root/bar values,
derives the outgoing edge release on final hash teardown and preserves exact
hash counts plus target safety. A separate finite-run EdgeAligned invariant
relates the parent bit to the actual strong bar value. The initial fixture
satisfies both. Probe 140 compares hash aliases, self-assignment and no-frame
liveness/path snapshots. AliasedParent now keeps optional hash membership
separate from occupied bar storage and actual captured singleton cell IDs.
Hash teardown drops its holder; only final cell detachment drops the actual
strong array value. HolderDetach plus scalar dispatch has whole-Option equality
to the existing scalar release kernel, including failures. Finite successor
runs preserve exact cell counts/occupancy, the actual strong array edge,
target topology/liveness, and separately hash counts. Eight Boolean alias-free
scenarios project to the complete original parent states; no universal
alias-free program refinement is claimed. Probes 141/142 cover direct escaped
reads, both release orders and duplicate aliases. Replacement objects remain
retained. TargetLifetime now also counts actual strong copied-value occurrences.
TargetCopies supplies copy/drop and acquire-before-publication replacement;
CapturedWrites composes captured-cell writes, copied-register operations,
self-assignment and reinstallation. Finite extended runs preserve hash/cell/
target ownership and target topology/liveness. Plain occupied values stay
distinct from tombstoned cells; non-target copies can survive target death.
143-145 compare replacement/plain writes, copied lifetime, reinstallation and
immediate write-triggered destruction. TextArena/ViewLifetime now supply one
shared text arena and target registry with optional task shapes, frames,
actual strong incoming values and captured scalar IDs. Every finite successful
schedule preserves holder/object caches, text-cell occupancy, view presence
and liveness. Ordinary writes share cell contents; local/rebind operations
change only one view's binding. Retirement preserves every remaining payload
and consumes duplicate positions by multiplicity. The final global release
reads the last releaser's current restored view before detachment. ViewAdmission now adds authorized dynamic admission from an explicit
unlocalized donor's actual strong register, plus matching-live-observer weak
admission and active frame-only weak upgrades. Finite mixed schedules preserve
ownership. Fresh re-admission keeps the recipient's escaped cells and adopts
the donor's current shape; prior private edits are discarded. Atomic authorized
inputs are assumed, not a proved actor permission or native weak-upgrade protocol.
This is not an end-to-end lift of CapturedWrites or shared parent-cell roots.
General mixed views and object graphs remain unjoined. See MIXED-OWNERS,
TARGET-LIFETIME, PARENT-RELEASE, BAR-CELL-ALIASES, WRITABLE-ALIASES and
VIEW-LIFETIME, VIEW-ADMISSION and SHARED-PARENT-VIEW for costs and assumptions.
The latter adds one actual occupied parent slot, tagged cell-holder registers,
active-view reads/copies and indexed final-holder detachment independent of
peer release order. Generic finite schedules
preserve cell/view ownership; two readers hold one object owner, while an
independent copy adds one. Both final-task and final-cell release orders succeed
with different private/source destructor observations. Probe 147 compares
sequential parent aliases, copied-value local access and destruction.
WritableParentView adds plain-cell occupancy, overwrite-triggered destruction,
frame-only retention and checked reinstallation from actual copied values.
The finite writable action set preserves ownership and supports independent
alias release, but does not yet acquire new aliases. Probe 148 compares four
sequential overwrite/frame/reinstallation/assignment executions.
MixedLifetime adds one authoritative scalar heap and mixed pending stack with
no permanent ARRAY pin. A hash frame transfers its saved cell holder without
copying the referent. The array frame survives an actual escaped-parent write;
the first pop restores the mutated cell, and the second uses the captured
array target and retains the restored selection through final observation.
149 compares the execution; initial, pre-cleanup and both actual post-pop states
have checked exact counters, occupancy, liveness, frame/depth and domain laws.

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

## Provider and backend extension register

1. Prove universal preservation for the joined MixedLifetime command set and
   define authoritative ordinary structural edits/local overlays. Do not
   discard pushes on scope exit or retain removed blessed children through an
   obsolete owning base. The two actual mixed pops and selected-view final
   observation are checked. Extend writable parent/view ownership to different replacement objects,
   weak RHS normalization, new alias acquisition, parent-hash membership/teardown
   and the mixed tagged restoration stack. The
   bounded strong/plain parent storage, reader-versus-copy ownership, caller-view
   dereference, actual-copy reinstallation, frame-only overwrite retention and
   final-cell/task release are checked. Join the earlier
   CapturedWrites cascade without duplicating actual stored values or importing
   a source view in place of the caller's local. Generalize beyond text children
   and one target.
   Refine shared persistent child inventories without confusing backing counts
   with logical owners, and measure/bound startup and retirement separately
   from selector switching. The bounded cascades and shared-view topology are checked.
   Removing permanent aliases
   without modeling those ownership edges is insufficient. The retained-catalog
   mixed-path join and one-stack cleanup are checked. Scale beyond the admitted
   domains, join the existing array-shape edits and explicit callback environments
   without counting physical persistent backing as logical owners. Elaborate topic,
   argument and other aliases without copying their cells. Preserve destruction timing; specify
   destructor calls, resurrection and concurrent last-owner release.
2. Extend the explicit tied-entry bridge to general lvalue/RHS/source evaluation,
   and instantiate complete reentrant code/request/backend root descriptors
   and provider contracts against the shared callback pool. The one-scope
   save/arm/install and first-cleanup bridge is checked. Specify cancellation
   delivery before proving interruption of callbacks.
3. Complete array providers: holes, extension, shrink/out-of-range restoration,
   deletion/existence, splice and autovivification; refine efficient persistent
   sequence storage and shape-override retention.
4. Extend source access mediation, RHS/lvalue evaluation order, globs/special
   providers and general heap reachability. Specify spawn/fork inheritance,
   generator parentage/abandonment and external singleton/sharing contracts.

See MODEL/COVERAGE for the complete distinction between observed behavior,
assumptions, checked laws and exclusions. POOL, UNWIND and EFFECTFUL-UNWIND
describe the current integration boundaries. No complete full-Perl/async-local
theorem is claimed.

WORKPLAN records the user's request to continue through the remaining design
obligations and the acceptance criteria. Single milestones are checkpoints,
not completion of the whole framework.

MixedLifetimePreservation checks universal Valid preservation for observer
setup, selection, parent capture and hash entry. Arbitrary task counts and
admitted strong/plain RHS values are covered. Full ownership, occupancy,
liveness and parent/child-role separation are preserved. Native fresh
publication, target/holder deltas and old-binding holder transfer are derived
from actual operations. Array entry, writes and both leave variants remain
before a joined finite-schedule preservation theorem can be claimed.

CellArenaLaws and MixedLifetimeRelease now prove generic scalar occupancy,
actual detached-payload ownership, surviving-payload preservation, total plain
batch detachment and pending target-release Boundary restoration. Remaining
owners prevent destruction. Both phases of the actual final 149 pop instantiate
these generic laws. The Boundary has five ownership fields; full frame/domain
Valid preservation still belongs to the enclosing array/hash leave proofs.

Hash cleanup and captured parent assignment now preserve all eleven joined
Valid fields for arbitrary admitted states and finite task counts. Array entry, array cleanup and the joined finite-schedule theorem now
complete this preservation layer; reachable-selector safety and complete selected-task unwind are now checked. Probe 150 independently checks weak-parent frame retention;
its last-owner observation is covered by the generic parent-write law and
closed entry/exit ownership certificates. FINALIZATION-PLAN records a proposed
read-only invocation-cell/ticket protocol; it is not a proved callback layer.

Reachable-selector safety now accompanies full ownership through admitted
finite schedules. From valid states with initially empty stacks, any completed
program leaves its selected task able to unwind every pending frame. The proof
uses actual positive detachment, pending-owner totality, surviving canonical
and private payloads, unchanged task selection and a decreasing frame count.
A checked malformed index-9 counterexample shows why ownership validity alone
was insufficient. Structural resizing remains outside this fixed-shape result.

The finalizer layer now enters from the actual 150 last-frame release, using
its shared scalar arena and counters. An explicit ticket defers weak retirement
and child/private-view cleanup. A real read-only invocation cell explains the
three rescue outcomes in 152, including @_ clearing inside local $_[0], referent
mutation and a second episode through the same dispatcher. Generic entry,
freshness, active-ticket, missing-slot restoration and read-only laws accompany
18 concrete boundary ownership certificates. The no-rescue case observationally
refines atomic 150, allowing its extra allocation tombstone. Universal callback
prefix ownership remains next; an explicit callback cursor now prevents
completed-instruction replay across pauses; exceptions,
cancellation and arbitrary object children are still open.

The callback now has actual instruction code and position. A successful tick
consumes exactly one position; finite scheduler traces advance by actual ticks,
while pause/resume preserve the rooted runtime and ticket. Concrete programs
resume after copy and after local argument clearing without replay. Public
WellFormed boundaries combine ownership, invocation/read-only provenance,
releasing task/private view, history and cursor phase; actual starts/prefixes/
ends are checked, and administrative pauses preserve them generically. Generic
callback-entry ownership is also proved. Arbitrary body-step preservation and
normal callback return totality remain the immediate next obligations.

Episode entry now publishes an awaiting-start marker. Cursor initialization
consumes it, ticks retain its consumed state, and successful scheduler traces
reject reinitialization from their current runtime. Concrete attempted restart
after rescue/argument clearing is checked. PublishedHistory additionally checks
dispatched-ID uniqueness and active-ticket publication; the older frontier-bound
predicate alone was weaker. The no-replay claim is about the authoritative
state-threaded scheduler, not arbitrary reuse of historical mathematical states.

All supported nonreturn callback instructions now preserve five-field Ownership
universally on success. Actual ticks and arbitrary successful scheduler prefixes
ending before return inherit that result; concrete rescue/local-clear prefixes
instantiate it. The shared proofs distinguish removed-holder debt from the
actual detached referent value. Plain referent writes also admit weak old values.
Runtime and generic proof imports now avoid concrete test modules. Full public
alignment/domain preservation and callback return remain next. A checked foreign
strong-child regression shows target accounting alone cannot guarantee return.

Callback WellFormed now includes the supported payload/role domain, bounded
read-only IDs and native frame/depth facts. Argument and saved-local cells are
parent capabilities, disjoint from array children. The private-view/retirement
relation is bidirectional; a lost-retirement regression rejects the stale-view
case. Generic domain transport covers erasure, fresh publication, text storage,
episode entry and local argument entry. Completed WellFormed callbacks project
to all eleven native ownership fields, and all three actual endings instantiate
that bridge. Stronger body preservation and total return are still open.

The full callback boundary, not just its five accounting fields, now survives
all supported successful nonreturn instructions and arbitrary successful
scheduler prefixes ending before finish. Read-only support permits retirement
of old escaped cells but retained invocation ownership preserves the current
argument's actual strong payload. Exact view/frame metadata, extended roles,
payload domain and ticket history are transported together. Both paused rescue
prefixes instantiate the generic theorem. Normal return with balanced argument
locals and then finite local unwind are the immediate next obligations.

Normal callback return is now total with explicitly balanced argument locals.
The proof removes actual arguments and invocation holders before deciding
rescue, retains caller/retirement identity in ReturnReady, and completes both
canonical and private cleanup branches. completeEpisode is the real shared
runtime suffix. All three return controls instantiate totality; 149's final
array pop after hash restoration agrees with atomic observations apart from
its invocation tombstone. Full post-return WellFormed preservation, finish
integration and finite argument-local unwind remain next.

Latest checkpoint: post-exit scalar writes now publish undef into the actual
retained cell before native dispatch, preserve carrier holders and derive full
native completion without an outer array context. Probe164's four cases now
compare, including no-write controls. Expanded checks cover real active entry,
scalar/object weak separation, exactly-once destruction and a second undef
write with full validity. Generic write laws have actual publication premises;
normal/throw examples share a restoration tail and END projects retained state.
Probe162's distance/length matrix is the next sequential fidelity gate, before
multi-object159 and general callback element access. See STRUCTURAL-PLAN.
Astra-high accepted164 after reviewing the actual guards, outgoing debt, real
native roots and independently rendered output. The generic writer permits any
live observed writable cell; retained-cell membership is established by this
fixture, rather than required by the API. Her next162 review gate is to check
actual restored identity and unchanged fillers as well as weak survival.

Probe162 now closes the bounded threshold matrix: all30 outputs match, with
exact saved-scalar restoration and unchanged filler identities checked beyond
the printed output. Validity follows actual entry, clear/fill, policy leave,
later clear and access removal. The next gate is a real suspended finalizer
that needs a peer to run and reply before it can finish. Astra accepted162 and
recommended this priority over generalized multi-target159 machinery. It tests
the current quiescent-only scheduler restriction directly. See WORKPLAN.

The peer-dependent finalizer seam now checks: one current shared heap plus a
runtime-free task-owned capsule; actual owner/peer local entries and last-owner
callback dispatch; actual request, peer view lookup/plain write, reply, resume
and native return. Generic laws preserve full native boundaries, and the whole
six-action trace derives from its initial heap. Early/duplicate resume/reply,
redispatch/start and owner continuation-return controls check.1955 declarations
pass the strict audit with485 build jobs,69 live probes and 53 unchanged oracle
comparisons. The async witness is not a Perl oracle comparison. The next gate
is the std-only two-worker Rust rendezvous, with no lock across suspension.
See ASYNC-FINALIZERS for the exact capsule roots, phase-provenance boundary and
remaining parallel/callback/provider obligations.
Astra-high accepted the bounded capsule/rendezvous seam. Her next transport gate
is a delayed first-request acknowledgment during a second request at the same
ticket/PC; match explicit request identities or isolate reply channels. The
current Lean reply consumes the current phase and guestReturn is an inspection.
The final1955th theorem composes the whole authoritative actual schedule.

Explicit request-ID delivery and acknowledgment-ID resume now check two waits
at the same ticket/PC, including old-ack rejection AFTER the new reply is ready.
The std-only Rust experiment passes three tests on two real workers, migrates
its unique heap-free capsule, preserves/restores both locals and completes the
real last-owner callback once. Readonly/strong writes and invalid peer rejection
check before mutation. A weakened identity guard fails the focused mutation
control. Evidence includes compiler/source hashes and actual run/test streams.
Astra-high independently checked all three tests and accepted this checkpoint.
Strict1955 declarations/469 jobs/69 live probes/53 comparisons pass. Native
samples include validation and scheduling, without throughput/refinement claims.
Next: overlap two target episodes on one heap, with A suspended while B starts
and finishes under the peer, then resumes A. Replace the singleton guard/table
without dropping the established single-target behavior; see ASYNC-FINALIZERS.

The two-target gate's first increment now factors a keyed referent-release
kernel. Exact singleton dispatch/drop equality covers all native inputs and
failure outcomes; generic laws check per-target count delta and guard locality.
Strict1955 declarations/473 jobs/69 live/53 comparisons pass. The shared
two-target arena, guard/capsule bijection, atomic busy-task rejection and B's
return into the pending peer action are still next; no overlap claim yet.
Astra-high accepted the exact singleton adapter compatibility: the complete
Option Runtime agrees for every input without a validity premise. Keep the
later two-target representation projection distinct. Its resolver must check
the full handle, including generation, against the correct target row.

MultiTargetFinalization now supplies shared-arena entry and keyed rows/task
capsules. Full handle/generation resolution, actual busy-slot rejection and
fresh-entry footprints pass. The selected peer's binding/context/pending work
are preserved alongside unrelated rows/tasks; the actual new capsule stores
the supplied return site. Astra accepted the bounded entry seam. Strict1955
named declarations/477 jobs/69 live/53 comparisons pass. Next prove the WHOLE
peer pop preserves pre-pop input on unsupported entry and establish return-site
provenance from A's matching request. Global ownership/bijection, callback
instructions, overlapping completion and two-target/singleton projection remain.

The whole peer-pop boundary now checks actual waiting/work request matching,
selected peer idleness, actual last-position transfer into the owning queue,
global holder multiplicity and A-task preservation. Late failed dispatch leaves
the pre-pop input intact. A successfully installed child's return site is the
matched original request. Astra accepted. Strict1955 declarations/481 jobs/
69 live/53 comparisons pass. Next child finish→awaitingChild/afterPop exactly
once, then peer reply while A stays parked; full new invariants/overlap/projection
remain open. No two-target callback execution has yet been claimed.

MultiTargetCallback/Laws now check registration/default callback operations and
the actual child-return protocol. Public finish uses its stored capsule, leaves
the original request parked, advances matching peer work awaitingChild→afterPop
once and consumes its callback slot. Repeated finish/tick/start reject. Astra
accepted this protocol boundary. Strict1955 declarations/485 jobs/69 live/
53 comparisons pass. Next peer write/reply and identity-checked owner resume,
then full global ownership/domain/bijection, overlap and singleton projection.
Canonical plain admission and actual surviving rescue owners remain explicit
invariant obligations; the retirement helper alone does not prove them.

The initial singleton representation bridge now checks actual counter/arena/
plain-child release, strong allocation, registration and observe equations,
including the admitted failure cases. Entry labels agree on all canonical
payloads; a live-weak control distinguishes generic display from text-only
labels and also checks actual public pop removes the old structural holder.
Whole entry/dispatch/drop and clear/finish correspondence remain open.

Whole first-target entry, dispatch and scalar drop now compare complete projected
Option Runtime results, including failures. Astra accepted the singleton-fragment
idle-slot premise and actual detached-payload provenance. Next default clear and
both finish outcomes, then generic new-runtime preservation and native overlap.

Both finish outcomes and the complete finish opcode now compare full projected
runtime and actual return history/consumed slot/observer, including failures.
The remaining bridge task composes admitted entry through registration and
three ticks, deriving argument identity/holder counts rather than assuming
intermediate endpoints. Invocation-scalar aliases >1 holder remain separate.

The three-configuration public singleton run now derives holder progression and
full projected callback admission and identifies the old generic three-tick
result with actual new finish. Generic public-pop/debt equations also connect
the real release to the old dispatcher. Next coherent arbitrary-source count
and phase derivation, then full generic composition and new-runtime invariants.

Generic actual public entry now derives fresh0→2, arena+1, scalar coherence,
exact capsule/ticket and one maintained/actual strong payload owner from the
original global ownership predicate and separate last-holder/last-owner facts.
Astra accepted. Next registration/observe/clear/retirement from those effects;
plain canonical multiplicity and ticket-history freshness remain independent.

Original-source ownership now derives actual registration/observe/clear,
readonly/ticket capability, observer liveness, complete scalar coherence and
one remaining invocation holder/strong payload owner. Canonical retirement
still needs full occurrence multiplicity, including retained peer holders.

Plain-drain totality and original canonical multiplicity/disjointness now check
with duplicate entries and independent retained holders. Next compose actual
invocation removal, full original-to-final counts and guest return. Stored weak
payload preservation does not equate observations across target retirement.

Generic original-source pop/default callback/retirement/guest return now completes
with all-cell count cancellation, actual terminal metadata and retained stored
payload preservation. Weak observations expire correctly. Next recover complete
both-target Ownership from actual final roots, then control invariants from a
valid control source; neither is inferred from helper count equations alone.

Actual final roots and counters now recover COMPLETE both-target Ownership from
the original public source and real execution. Next initially Valid control
closure and protected parked/answered argument capabilities at each suspension
boundary; full Valid and arbitrary async schedules are not inferred yet.

All five actual guest phases now preserve ticket history, episode publication
and scheduler selection from initially Valid control. Unrelated capsules keep
their actual strong invocation payload, readonly scalar, whole task/row and
request/control association. Intermediate whole ownership and remaining
domain/guard/peer fields still need full Valid composition; arbitrary async
interleavings remain a separate gate.

Whole Ownership now holds at every actual body prefix from original public
source assumptions. Prefix control no longer depends on successful future
canonical cleanup. Next domain/guard/peer preservation and source-composed full
Valid; arbitrary intervening peer operations remain outside this composition.

Full peerContinuations now holds at all five guest phases. Two-task guest
availability excludes outstanding waiting-owner work but admits a preserved
foreign answered capsule. Next domain and guard closure, then full Valid.

Complete guardsAndCapsules now holds at all five guest phases, including both
association directions and complete current capsule contracts. Next domain
preservation and source-composed full Valid.

The complete domain and ALL Valid fields now hold at every actual default guest
phase from the original source. The public theorem derives successful execution
and actual cleanup, with separate scalar-holder/strong-owner admission facts.
Shared canonical children stay occupied through remaining holders; expired
observers need allocated IDs only. This closes the generic uninterrupted first-
target/guest-return path, not arbitrary async-step or parallel preservation.

Target symmetry now checks actual owner-counter operations and the entire
referent-dispatch Option result, including failure, together with complete
storage ownership and physical observations. Public allocation/entry and whole
Valid symmetry remain before full guest-execution transfer to either target.

Whole actual acquisition/allocation/entry/dispatch/drop now commute with target
renaming, including failure. Config/state involution and physical destruction
event order check. Next public pop, callback execution/return and complete Valid
symmetry, then transfer the guest theorem to either target.

Public pop, registration, argument/canonical cleanup and whole guest/peer return
now commute, including failure. Actual waiting-request matching remains exact.
Next whole finish/tick and complete Valid symmetry before execution transfer.

Whole actual finish/tick symmetry now checks, including all failed branches
and both owner-survival/retirement outcomes. Next complete Valid symmetry and
transfer of the generic guest execution to either logical target.

Complete Valid symmetry now checks, including episode-inventory permutation
and unchanged chronological dispatch/return order. Next the original-state
public execution theorem for either target, reusing the first-target result.

Either-target actual public pop/start/three-tick execution now derives complete
Valid at every original-state boundary and the observed running PC-1 request
capability. Peer availability remains separate. Next current-state async-step
preservation and the peer-return composition, then native overlap.

Actual successful guarded resume now preserves complete Valid from the current
state without old entry storage/frontier inputs. Request's current storage
frame also checks, but full request publication and reply's intentional plain
shared-cell write remain next, followed by current callback steps/composition.

Actual requestPeer now preserves full current-state Valid and is total from
the observed continuation plus a distinct idle peer with no pending work.
Next reply's current-view resolution, alias-visible plain write and complete
validity, then callback steps and interrupted-path composition.

Actual reply complete Valid, conditional totality, current-view alias visibility
and failed-match nonpublication now check. Next current PC-specific callbacks:
clear has at least two holders; finish must support surviving scalar aliases as
well as last-holder detachment. Then interrupted peer-return composition.

Current registration/PC0 observation now have full Valid preservation/totality,
with explicit actual observer/invocation identity and child peer-link framing.
Current PC 1 clear derives real extra+2 to extra+1 execution from original roots,
retaining the strong scalar and extra aliases. Next full clear Valid and both
current PC2 finish branches; raw observer bounds do not identify invocation.

Current clear full Valid and totality now check with extra aliases. Next PC2's
three outcomes: surviving invocation scalar, expired invocation with another
strong target owner, and full canonical retirement, each with actual return.

Current PC2 readiness, exhaustive ownership cases and shared consumed-prefix
return laws now check. Saved authority yields actual guest/peer return totality,
foreign roots protect strong arguments, and actual return repays exactly one
ticket debt. Per-branch footprint/ownership and full finish Valid remain open.

Shared finish closure now derives actual return success and all seven Valid
fields from the original ready source plus a branch-derived consumed footprint
and ownership. The three actual storage branches remain next, starting with a
surviving invocation scalar alias. No public finish theorem is claimed yet.

The actual surviving-invocation-alias finish path now derives its footprint,
Ownership, successful public finish and full Valid for guest or peer return.
The scalar/target survive with unchanged payload-owner table and canonical
children. Next final-holder detachment with another strong owner, then retirement.

Actual final invocation detachment and the second public finish path now check.
A different strong payload keeps the target/canonical children live while the
invocation scalar expires; actual return restores full Valid. Next zero-owner
canonical cleanup and retirement, then combine the exhaustive public cases.

Zero-owner canonical retirement, exhaustive current finish and all-running-PC
tick totality now check. Actual supported callback/rendezvous schedules and all
successful prefixes preserve full Valid. Next real needsPop peer-pop source,
including child entry and suppressed/no-child paths, then native overlap.

Real needsPop authority, actual preparation and exact public dequeue/release
composition now check from the original valid source. Final outgoing holder
identity is disjoint from every remaining root. Next no-child publication and
distinct-target fresh child entry; neither is yet in the schedule fold.

Waiting-target no-child execution, distinct-target inactive guard and shared
no-child full Valid closure now check. Actual aliased-scalar and existing-hole
peer pops derive full Valid from original source. Next final plain/weak scalar,
nonlast strong owner and genuine distinct-target child entry.

Final scalar nonlast-target and plain/raw-weak peer pops now derive actual
public execution and full Valid. The waiting-target discriminator is complete.
Next genuine distinct-target last-holder/last-owner child entry, then general
peerPop schedule composition and native two-worker overlap.

Genuine distinct-target last-owner peer pop now derives actual fresh child entry
and complete all-cell/both-target Ownership, exact parked owner/request and saved
peer return. Next all remaining entry Valid fields, then child callback/return
composition, general peerPop schedule admission and native overlap.

Actual fresh child entry now has all seven Valid fields. Exhaustive public
peer-pop totality/preservation and explicit empty-view rejection now check.
The existing interrupted schedule runner includes peerPop with all successful
prefixes Valid. Next native overlapping targets on two workers and a final
framework review of semantic coverage, cost contracts and implementation gates.
