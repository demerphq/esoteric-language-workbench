# Codex: ordinary Perl, async and local

This branch, `codex/perl-formal-semantics`, starts from workbench `main`.
Its active project is `formal/`: a readable and Lean-checkable account of
whether asynchronous suspension can preserve ordinary Perl's `local`.
Ruperl development remains paused. Do not edit the sibling ruperl repo.

Read `formal/README.md`, `formal/docs/MODEL.md` and `formal/docs/STATUS.md`
when present. The old calculator, CLAUDE.md template and workbench experiment
history are reference material, not this project's semantics or instructions.
Do not install template hooks or import template model-tier approval stops.

The user explicitly selected ordinary pure Perl, not XPerl, for this study.
Use installed mainline perl-5.44.0 as the behavior oracle. Read public language
manuals and independently authored Perl programs; do not inspect interpreter
implementation internals or XS. Existing source/binary layouts and refcounts
must not constrain the mathematical description.

Separate observed Perl behavior, modeling assumptions, proved theorems and
open obligations. A small kernel is not a full formalization of Perl. Keep
state effects on exceptional exit; local restores bindings, not the heap.
Prove structural task isolation separately from value isolation through shared
references. Explicitly specify suspend/resume, unwind and cancellation delivery.
Spawn inheritance, magical variables, aggregate elements and native effects
need their own contracts before claiming support for them.

When composing providers, keep one authoritative tagged restoration order.
Prove laws about the actual completed trace and still-pending suffix; retain
the failed frame when a case is outside the model. Distinguish an unsupported
model boundary from a Perl exception. Include cells retained only by saved
frames or escaped references in allocation bounds. Stable canonical encoding,
trace instrumentation costs and source-level handler elaboration are separate
obligations, not consequences of a successful unwind-order proof.
For shared allocation, combine global root bounds with preservation of every
older cell's contents; well-formedness alone does not exclude data clobbering.
An exclusive saved-frame witness must allocate its cell after fixed bases are
established, or those bases still provide another root.
For effectful cleanup, pass post-tick context to older restorations and relate
dispatches to completed frame positions plus the current active occurrence;
fresh ticket IDs alone do not exclude replay. Prepared callback frames do not
prove source arming, reentrant-local semantics or allocation safety of callback
code/backend roots. Do not schedule both old restore handlers and new frames.
Arming needs an operational prefix law before installation dispatch, not just
a completion relation that may erase internal events. Compare a scope through
its first restoration and derive that attribution from actual stack/history;
an identical older request or label can legitimately produce a later error.

Use Lean without sorry, admit or new axioms. Pin the toolchain and record an
actual checker run before calling a theorem verified. Prefer standard Lean
libraries over Mathlib for this kernel. Keep oracle observations independent
of the model and retain executable/source identities and stream/status bytes.
Tools should be Perl or Lean; do not add Python dependencies for this project.

The primary agent implements. Astra-high provides the user's authorized
planning and milestone oversight, not routine development. Stage new files
immediately and commit coherent increments regularly. Compose messages with
git-compose-commit --subject and body options; never git commit -m. Subjects
fit 72 columns, have no final period and describe the outcome; wrap prose at
72 columns. Do not publish or push unless requested.

Translate proof milestones into concrete core-design consequences; keep
`formal/docs/CORE-DESIGN.md` current. Favor composed execution witnesses and
explicit contracts over theorem-count growth. For reentrant scopes, track
identity-sensitive actual push/pop history across call boundaries. State the
extent of modeled lexical scopes and distinguish a stalled nested adapter from
an outer cleanup engine's unsupported flag. Callback closures can retain roots;
stack-order proofs alone do not establish their memory safety.

Callback pool milestones must use the current shared heap/frontier on resume.
Prove exclusivity against actual saved restoration frames as well as ordinary
bindings. Root-bound contracts do not establish root completeness for opaque
closures or GC safety. Separate allocation-only old-value preservation from
intentional shared writes, and require an explicit write footprint when
claiming old-cell preservation for provider ticks.

Preserve ordinary Perl deterministic destruction semantics and weak references.
Refcount-compatible logical strong ownership is the baseline; a tracing scan
must not arbitrarily delay observable DESTROY. Distinguish retained cell handles,
strong object-reference value occurrences, weak references and physical COW
backing ownership. Ghost history adds no logical owners. Do not equate a root
set with ownership multiplicity or host Arc counts. Check destruction ordering
against pure-Perl probes; weak refs in the nonresurrecting fixtures stay visible
inside DESTROY and clear afterward. General destructor code/resurrection,
cycles and global/concurrent teardown remain explicit obligations.
Saved weak-valued local state must remain weak and can be invalidated while
buried; WeakSlots compares 131/135 for unaliased values. CellOwners now compares the selected writable saved scalar-cell case in 134.
General source/task/callback composition remains open. Destructor error
handling is distinct from ordinary tied cleanup.

Track topic, argument and other alias families explicitly; see ALIASES. Saved
scalar-cell identity differs from copied saved values. Weak observation must
consult current shared liveness. Generation-registry bounds do not prove fresh
generation allocation or efficient last-owner detection; publication of a
retired generation can revive a stale handle if freshness is not enforced.

For scalar-cell ownership, prove both directions: every holder resolves and
every occupied cell has a holder. Count strong referent ownership once per
occupied cell, separately from duplicate cell aliases and independent value
copies. Comparison fixtures must write/read via actual captures, not literal
cell IDs that could mask bad alias selection. Cell topology does not establish
object-generation validity or efficient reference-count maintenance.

For shared scalar ownership, keep peer holdings read-only and outside local
capture/value registers. Count shared occupied cells once plus independent
value occurrences per real finite task. Cell topology alone does not establish
referent liveness; require the separate remaining-global-owner property. State
cross-task destructor context as an async policy. Peer folds are specification
costs, not evidence of efficient counters or native atomic release.

CounterScopes implements every bounded CellOwners.Action through concrete
radix counters, composing CounterRelease/CounterAcquire with write/enter/leave.
Keep reference scans outside the actual fast path, derive counter deltas from
real source operations, and prove full state projection plus cache preservation.
These refinements do not cover aggregate backing ownership, source access
authority or native sharing protocols. Option failure records no prefix trace or reason; it does not
prove rollback of effects. Key-path bounds do not bound list cell/event costs,
encoding, integer arithmetic or native concurrency. See COUNTERS.
Copy weak values against current shared liveness and count the resulting value,
not the raw weak tag. Occupied expired weak/undef copies succeed as actual undef
registers; missing cells fail. Serial weak-copy/release orderings do not prove
a native atomic weak upgrade or that every registry-live object has an owner.
Acquire replacement ownership before releasing the old value, including same-
object writes. Move the current cell holder into saved state on entry; restore
the saved identity before releasing the outgoing holder. Count multiplicity even
when a coherent noncanonical stack restores the same cell. Avoid unqualified
no-scan/constant-time claims: owner enumeration is removed, but list-backed
cell length/append and history operations still traverse data.

ElementOwners now joins two admitted radix entries per task to a protected
Task.saved ledger: two concrete current heads plus one resolved holder per
element frame. Raw scalar enter/leave cannot operate on that ledger. Raw frame
data, cached identity and physical backing are not separate logical holders.
Base metadata is nonowning; inherited selections/saved frames retain its cell,
but all-task permanent overriding can let it die. No arbitrary reset/erase,
empty-view spawn or ID reuse is admitted after that death. Structural rebind
is not ordinary Perl assignment. Keep identity bridges separate from payload,
source/provider and effectful-destructor refinement. Function task/scope maps
still lack native lookup/retention bounds; see ELEMENT-OWNERS.
The required target includes array elements (`$foo[1]`) and mixed paths such as
`$foo[1]{bar}[2]`. Their existing shape/selector/path models must join lifetime
accounting; the two-place hash-entry result does not discharge that obligation.

ArrayOwners now joins one dense array per task to a shape-plus-frame ledger.
Saved signed selectors restore against current shape; release the cell actually
displaced, not the original temporary. Tail push is essential for testing a
negative selector's changed target; void shift can destroy the temporary before
exit. Duplicated cell positions count multiplicity. Shape/ledger traversal is
an explicit list cost; do not call it constant-time or owner enumeration.
The fixed admitted container itself is outside teardown. Actual mixed-path
capture must retain its final container and use one tagged restoration stack;
do not combine independent protected ledgers or count frame metadata twice.
See ARRAY-OWNERS and probe 137. Generic counter release/topology and scalar
ledger helpers are shared with ElementOwners.

MixedOwners now uses one tagged stack and actual typed parent reads on the
shared strong/weak heap. Roots/erase are proof-only; initialize counters from
the projection once and use post-restoration roots for release commutation.
Runtime saved remains empty. Protected external aliases retain all five admitted
containers and preserve initially live bits; this is not frame-only retention
or general container teardown. Probe 139 now has a separate lifecycle projection;
it is not an end-to-end mixed-heap teardown comparison.
Restorable checks hash raw/resolved correspondence; it does not promise array
selectors stay in range. Full-handle classification does not prove generation
allocation/reuse. The actual successful-array-leave theorem fixes the captured
container, preserves other views and pops one frame. Scalar parent mutation
cannot retarget that frame. See MIXED-OWNERS and probes 138-139.
Match source evaluation order in fixtures: capture the temporary before reading
through it for copy/weaken, and observe actual stored weak cells. Use builtin
weak operations in these pure-Perl probes rather than XS-backed utility modules.
Unchanged replacement shapes mean unchanged cell identities, not invariant weak
reads or value isolation. Probe 139 exposes lifetime ordering after explicit
strong aliases disappear; frame-owned retention is a proposed mechanism, not
evidence about Perl's internal frame representation or exact owner count.

TargetLifetime separately admits one text array, a last-parent edge and nested
frame target holds, with incremental radix counts. Restore before releasing
the frame target; last release observes the actual restored shape/cell heap,
retires weak identity and detaches children. Reject outgoing-cell aliases and
occupied fresh IDs rather than silently erasing/overwriting live cells.
TargetTopology now preserves exact dedicated text-arena occupancy, target counts
and shape/registry liveness across finite successful executions from Valid
states. Arbitrary malformed heaps do not satisfy that premise.
ParentRelease joins one actual root/bar edge to the lifecycle: final old-hash
release reads its unaliased strong bar value and triggers target release.
Finite programs preserve hash counts and target safety; a separate EdgeAligned
invariant relates the parent bit to the actual stored strong edge. The initial
fixture satisfies both. Probe 139 now uses that parent-triggered projection.
Probe 140 compares unblessed liveness/path snapshots, not full destructor traces;
141's read-only escaped bar cell is now joined by AliasedParent, with optional
hash membership, singleton cell identity, actual captured IDs and radix holder
counts. Only final cell detachment releases its one actual strong array value.
HolderDetach supplies the common operation; CellDetachBridge proves whole
Option equality to scalar release, without imposing its destructor context.
Finite successor runs preserve cell/target safety and separately hash counts;
the initial-program theorem conjoins both. Reference projection covers eight
Boolean alias-free scenarios, not arbitrary programs/failures. Probe 142 checks
direct captured-cell reads and both release orders. Render all event intervals
in visible-destructor comparisons. Duplicate read-only IDs are interchangeable;
the LIFO fixture does not claim a named-register or writable-alias protocol.
TargetLifetime now also counts default-empty real copied-value registers;
only strong occurrences of its target add owners. TargetCopies implements
acquire/copy/drop and published parent replacement. CapturedWrites joins
writable bar contents and actual copied-register reads to the existing base
executor. Acquire incoming ownership, publish bar and parent bit, then release
the actual old value; use releaseTarget rather than clearing the new bit on
self-assignment. Plain/non-target final cell detachment does not decrement the
tracked target. Public writes/copies admit only plain values and the old/retained
replacement ARRAY; the low-level dispatcher is not a general object finalizer.
RHS weak values copy through current registry liveness, not raw weak storage.
Finite extended programs preserve hash/cell/target ownership and target liveness.
143-145 check copy-held lifetime, replacement/plain writes, reinstalling from
the actual saved copy, sole-owner self-assignment and immediate write-triggered
destruction. Destructor callbacks still read only their own selected element;
do not infer arbitrary callback access to the newly published bar/weak state.
TextArena/ViewLifetime now join admitted task-relative ARRAY views to one shared
text arena, cell-holder table, target counter and weak registry. Explicit incoming
strong values and frames own the target; each present shape contributes children
once. Do not sum two task reads of one shared owning cell as two value owners.
Finite schedules preserve all caches, cell occupancy, view presence and global
liveness. Nonfinal retirement detaches one view; final release reads the actual
last releaser's restored view before detachment. D(A)/D(B) is a proposed async
policy, not ordinary Perl evidence. 146 compares the single-view element alias.
Global-last frame exit is a durable control, not only last incoming-value drop.
Selection changes only the selector. Task.empty checks two list heads; root and
owner folds are initialization/proof work. Retirement performs one release per
position, with additional list/key/history costs, not a whole-operation linear
bound. ViewAdmission extends initial views with explicit authorized fresh
admission from an actual strong donor slot and unlocalized shape. Weak fresh admission
also needs that donor; active weak upgrade needs no existing value slot and
keeps frame-only local state. The observer is shared fixture input, not a proved
recipient-held register. Re-admission discards prior edits, retains recipient
captures and never reconstructs a stale base. Exact attachment inventories,
success and finite-schedule preservation are checked. Cross-task permission,
native atomic weak upgrade, cheap startup/fork and compressed shared view-node
ownership remain unproved. The fixed strong parent-cell bridge is described
below; writable parent edges and the mixed tagged stack remain unjoined. See VIEW-LIFETIME, VIEW-ADMISSION
and prior chapters.
Use constructive Fin equality in proof inventories; Std ordering packages can
silently introduce Classical.choice, which the strict audit rejects.
Keep these boundaries visible in reports.

SharedParentView joins one fixed strong scalar slot to the shared task-view
layer. Context zero is that actual occupied value plus its source inventory,
not an extra strong alias or user task; positive contexts are real tasks.
Reader aliases count only cell holders, independent copies add object owners.
Parent load supplies identity; dereference MUST select the caller's active
view, including locals established through another reference. Inactive reads
are unsupported until admission. The identity borrow cannot escape or suspend.
Active parent copy preserves frame-only private views. Final scalar detachment
releases its one actual value and source children; final task release observes
its private restored view. Source-view finalization is an explicit own-element
policy, distinct from the real caller restored before return; no ambient
callback-local theorem follows. Probe 147 compares sequential parent aliases.
ViewFraming derives unselected-context protection from actual commands; do not
add runtime whole-source comparisons. One per-cell source inventory is bounded
and has real child roots, not a general arbitrary-graph ownership design.
Writable parent contents/hash teardown, mixed tagged frames, object children,
native maps and parallel protocols remain open. Indexed parent-cell holder
release supports independent task release order; removeAlias proves actual
loaded ownership and exact prefix/suffix preservation. List indices shift and
removal traverses its prefix; do not claim stable IDs or constant-time release.
See SHARED-PARENT-VIEW.

WritableParentView extends the shared source slot to mutually exclusive
occupied undef/text. Reader aliases keep the scalar alive without owning its
former array. Plain overwrite publishes the payload then releases the actual
source strong value; frames/copies can retain task-private locals. No callback
reads the new parent during DESTROY, so publication order is not a reentrant
observation theorem. Source reinstallation resolves an actual independent
copy and admits its unlocalized shape, adds one owner, retains the RHS and
restores caller selection. Pending donor locals reject fresh source admission.
Same-target identity updates require actual source/destination authority;
writeAlias checks both registers, not just one same-cell fixture name.
The finite writable set releases existing aliases but does not acquire new
ones; different objects, weak RHS, hash teardown, mixed frames and source
elaboration remain unjoined. Plain register copies are outside its ARRAY-copy
API. Probe 148 compares four independent pure-Perl sequences. See
WRITABLE-PARENT-VIEW for the domain and costs.

MixedLifetime is the new joined executor: one generic scalar table, one holder
table/target counter/registry, retained lexical HASH and one tagged pending
stack. Actual hash localization transfers the old cell holder into its frame;
it does not add a separate referent owner. Array frames hold captured target
handle/selector/old child and add one target owner. Never rewalk the now-mutated
parent at cleanup. prepareArrayExit retains the actual restored private view
through releaseValue's final observation, then detaches it; canonical fallback
must not mask a missing restoration. Probe 149 and complete before/between/after
ownership checks cover both actual pops. The all-Nat inventory certificate is
proof-only; do not rebuild roots in runtime release paths. Generic final selected
observation and projection laws are checked, but universal joined-command
preservation is still next. No structural edits or strong array children yet.
A disposable private snapshot loses pushes during local; an owning stale base
pins removed blessed children. Define authoritative ordinary structural edits
plus local overlays/association lifetime before claiming those cases. See
MIXED-LIFETIME and WORKPLAN. The user requested sustained completion work;
commit/push verified checkpoints and continue, not a final answer per milestone.
Run git push as a standalone command so its approved prefix can be recognized;
a multi-command cell can fail under restricted SSH/network execution.
MixedLifetime.Valid additionally separates proof-only parentCells (bindings,
saved hash cells, writable parent captures) from childCells (canonical/private
array positions and saved array children). Otherwise a valid child alias can
write a strong reference and break the bounded child-domain premise; regression
candidate childCaptureCandidate is now rejected. Do not add a runtime census
for this capability invariant or describe it as a Perl scalar type restriction.
The final weak-definedness renderer must use the stored observer handle and
registry, not just cfg.target's registry bit.
MixedLifetimePreservation now proves full Valid preservation for observeParent,
select, captureParent and enterHash at arbitrary task count. Generic measure
and root balances use constructive Fin equality. Hash entry's fresh parent
cannot be an old child; only its new payload adds a referent owner. Next prove
array entry, captured writes and both leave variants before deriving a universal
joined finite-schedule law. Existing closed two-pop checks are not that law.
CellArenaLaws proves generic HolderDetach occupancy, positive-count totality,
surviving payloads and actual detached-value owner balance. MixedLifetimeRelease
proves total plain batches, five-field pending-target Boundary restoration,
remaining-owner protection and selected-inventory retirement. The Boundary is
not public Valid: callers still establish frame/depth/domain/role fields. Both
actual final149 phases instantiate these generic laws. Do not count a returned
detached payload as an extra independent value owner. To keep the strict audit
constructive, when omega must close an Exists/record goal from impossible
arithmetic, first prove `have impossible : False := by omega`, then use
`False.elim impossible`; implicit contradiction can pull Classical.choice.
MixedLifetimeScopes/Writes now establish full Valid for hash pop and actual
captured-parent publication/release at arbitrary task count. Only array entry
and array pop remain before the joined finite-schedule law. Probe 150 enters
through an actual live weak parent; source scalar aliases count cell holders,
not duplicate strong values. Expired/mismatched-generation resolution is not
an autovivification contract. FINALIZATION-PLAN is explicitly planning evidence,
not a checked effectful callback extension.
MixedLifetimeArrayEntry/ArrayExit now prove full Valid for actual successful
array entry/pop. MixedLifetimeSchedules folds all seven actions at arbitrary
finite task counts and proves valid successful prefixes; 149/150 instantiate
that fold. Success is a premise: Valid alone permits out-of-range pending
selectors. Next retain actual resolveIndex evidence and prove reachable-selector
safety/total unwind, then extend structural edits and finalizers. For constructive
Nat list membership, install local BEq/ReflBEq/LawfulBEq rather than importing
Std order-derived equality instances, which can introduce Classical.choice.
MixedLifetimeSelectors proves Safe preservation alongside Valid. Entry exposes
its actual resolveIndex equation; fixed-length replacement preserves pending
selector reachability. MixedLifetimeTotality proves each nonempty Valid+Safe
stack pops and full selected-stack unwind terminates with both invariants.
The composed result starts from empty stacks and a successful admitted program.
A malformed index9 regression is Valid but unsafe and cannot pop. Do not extend
this fixed-shape totality theorem to structural shrinking/autovivification.
Probes 151-153 are oracle-only structural/finalizer controls. Positive restoration
can recreate holes after clearing; shifted temporaries can survive their local
and stale owning bases must not retain saved objects after real deletion.
Negative -2 local over a cleared array in 5.44 leaves length 0 while saved weak
remains live through END, then DESTROY during shutdown. Treat that as a versioned quirk/open
fidelity decision, not a proved normal release or permission for hidden owners.
Probe 152 clears @_ with no extra strong argument-cell temporary and records invocation
cell retention, value/cell rescue, read-only errors, local rebinding and referent mutation.
MixedLifetimeFinalization enters at actual final ARRAY pop150, uses the same
arena/counters and adds explicit continuation-owned invocation/argument/local
roots. Ticket metadata is nonowning. Rescue values live in task copies; cell
rescues in actual captured registers. Return drops internal roots while active
suppresses duplicate dispatch; both rescue drops create ticket1 via the same
dispatcher. Readonly uses scalar identity; missing argument slot0 restores its
saved holder after @_ clearing. Probe152 compares elaborated observations, not
identical parsed source/Perl exceptions;18 actual Ownership certificates are
concrete, not universal callback-prefix preservation. Next add real callback
cursor + ticket/task/view/roots invariant. suspend=id is only inert pause.
MixedLifetimeCallbackCursor now carries real code/next-position/ticket/task.
Ticks consume exactly one position; successful scheduler traces advance by
actual tick count. Paused/done cursors reject ticks; pause/resume retain runtime
roots and next instruction. Actual three programs execute through it, including
pauses after rescue and cleared local argument. WellFormed joins Ownership,
Aligned, FreshHistory, code bounds and phase; starts/prefixes/ends have concrete
certificates, administrative preservation is generic. FinalizationOwnership
proves generic entry from zero-owner boundary. Next prove arbitrary supported
body-step ownership/alignment, return totality and generic no-rescue refinement.
Cursor start now consumes Runtime.awaitingStart, published only at beginEpisode;
return clears it and ticks keep it consumed. Successful scheduler traces reject
reinitialization from their current runtime. Historical immutable proof states
are not independent execution handles. PublishedHistory requires Nodup dispatch
IDs plus active membership/latest frontier; FreshHistory alone only bounds IDs.
Actual restart-after-rescue/argument-clear controls reject start at position0.
CallbackPreservation now proves all supported successful nonreturn instructions,
actual ticks and successful scheduler prefixes ending before return preserve
five-field Ownership. Concrete rescue/local-clear prefixes instantiate it.
This is not full WellFormed/domain preservation or total return. foreignChild
formally satisfies target-only Ownership while return fails on a foreign strong
child. Next transport admitted payload/plain canonical/private/saved-child domain
and role separation with ticket/view/invocation alignment, then return totality.
Runtime/generic proofs now import their actual dependencies, not test modules.
CallbackDomain adds scalar admission/plain child inventory, extended parentRoles
(native parentCells plus invocation/current/saved argument roots), separation
from children and readonly-ID bounds. Generic erasure/fresh/text laws plus actual
entry/local-entry preserve it;18 concrete boundaries checked. Public WellFormed
also carries NativeAlignment: exact depths/targets and bidirectional views vs
pending private retirement (depth0/matching task/cells). forgottenRetirement
regression rejects deleting both records; second episodes can have neither.
Completed WellFormed projects to all11 native Valid fields, but Runtime readonly
permissions persist. Next transport stronger domain/alignment through body steps
and normal return; do not confuse accounting-prefix preservation with those.
CallbackContext now proves full WellFormed preservation for supported successful
nonreturn instructions/ticks and arbitrary successful pre-finish schedules.
ReadonlySupport allows unchanged/absent old read-only payloads; post Ownership
plus retained invocation root rules out absence for current arg. Context keeps
exact frames/views/depth and ticket/task/registry/canonical metadata. Actual paused
prefixes instantiate the full theorem. Finish is excluded; next normal return
with argumentFrames=[] then actual finite local unwind. Current cursor is
straight-line: monotone PC is not a general guest-loop restriction.
CallbackReturn now proves actual normal return total under supported Ownership,
Domain, NativeAlignment, Aligned, active ticket and argumentFrames=[] assumptions.
Actual argument/holder removal leads to ReturnReady (no internal roots, active
body pin, caller+retirement preserved), then real completeEpisode handles rescue
or zero-owner canonical cleanup and matching private retirement. Three152 controls
instantiate totality;149 comparison is final ARRAY pop after HASH restoration.
This is existence, not full post-return WellFormed yet. Next prove returned public
boundary + finish integration, then actual finite argument-local unwind.
CallbackCompletion now proves full actual normal-return Completed plus cursor
finish WellFormed preservation and balanced-finish totality. Canonical and private
retirement restore ordinary ownership/domain/native alignment with no stranded
zero-depth view; dispatcher history and readonly metadata persist. Three152
controls instantiate generic body+finish laws. Next actual finite argument-local
unwind must discharge the balance precondition before finish is generally total.
CallbackUnwind now proves actual leaveArgument totality/decreasing frame count
and finite unwind preserving Ownership/Domain/Context/ReadonlySupport. Cursor
finish calls returnWithArgumentUnwind; finish totality has no balance premise,
and successful full callback schedules preserve WellFormed. Nested locals plus
argument clearing instantiate automatic return/native Valid. Probe154 is an
independent oracle-only weak original/outer-cell lifetime control. Epilogue is
one tick, linear in frame count; no suspension-between-pops claim. Next generic
no-rescue refinement, structural/general graphs and interrupted cleanup remain.
Astra's next graph gate is probes155-156 (oracle-only): blessed lexical scalar
identity survives ref release/overwrite; actual hash-local pop restores binding
before outgoing blessed scalar DESTROY; clearing its child ARRAY invokes nested
child DESTROY while parent weak remains live. Intercept blessed last-holder
release before tombstone, account Ref-to-cell in holder ledger, use per-target
tickets/nested cursor continuation; unblessed must refine HolderDetach. No-rescue
alone does not imply passive body: dropCapture may remove pre-existing captures.
Retirement refinement must use post-callback guest state, or explicitly restrict
to a passive body. Full terminal projection is not future-allocation simulation.
CallbackRetirement proves actual zero-owner completion preserves post-callback
payloads/events/task state except deferred view removal, with exact registry
retirement, unchanged counter table, same-length Subheap and retained caller.
The152 no-rescue release instantiates it. This is a suffix law, not full passive
callback/atomic equivalence or future-allocation simulation. WORKPLAN now has
one current status and explicit next gates instead of stale repeated next steps.
ScalarFinalizationEntry/Examples now check actual prepareHashExit + blessed-last
holder transfer into Phase.lease, preserving actual cell contents and one ARRAY
child owner. Unblessed pop refines detach only; detached payload debt still needs
dispatch. Nonfinal blessed uses old kernel. Actual enterHash/source undef/pop
witness restores original binding with live child. Entry only, not full156.
Phase.lease is the target scalar, not readonly $_[0]. Next derive ancestor roots
from one saved parent continuation, parameterize child ownership and resume on
one shared heap; native reentry specializes empty ancestors. No hidden captures
or second independently mutable ancestor-root inventory.
FramedOwnership now generalizes the existing child boundary; Ownership is its
empty specialization. Frames store target/task/identity/next once, root inventory
is pure projection, no second heap. Entry bridge accepts existing same-memory
runtime/sidecars. Generic callback entry and actual parent-undef→child dispatch
preserve framed ownership. Parent opcode retains non-dispatch stores; actual
child start consumes registration/savesPC1. Prepared156 executes child pause/
resume/return, consumes child control into parent once, releases target lease
and reaches native Valid. 156 now elaborated model comparison, parent readonly
argument cell/scalar refs+generation weak registry still omitted. Returned framed
ownership has concrete all-Nat cert, not universal framed body/return law; next
prove it. Parent scalar and ARRAY ticket IDs have distinct target kinds.
FramedFinalizationReturn now proves generic framed actual invocation release
and completeEpisode totality/ownership with no private-view continuation, both
zero-owner canonical retirement and rescue. Ancestor multiplicity+occupancy+
Subheap preserves exact parent payload. Actual156 drop/completion instantiate;
its cleared body input still has closed certificate. General framed arguments/
locals/domain/private retirement/full schedules and final scalar release remain.
FramedFinalizationBody now proves actual argument clear total + framed ownership,
domain/context/readonly + Aligned(ticket.cont=waiting)/NativeAlignment. Repeated
argument IDs count multiplicity. Old [] helpers are corollaries.156 cleared-state
ownership/domain now derive from actual start/observe/clear; ready Domain from
actual invocation removal, no former closed intermediate certs. Initial Domain
still fixture fact. Next relative return-ready/actual finish/resume and generic
singleton cleared-parent lease release →native Valid; permit surviving aliases.
FramedReturnReady generalizes core ReturnReady (old [] API). Generic balanced
preparation retains real ticket/waiting/task alignment after internal roots go.
FramedFinalizationHandoff proves total balanced no-private native return, actual
successful finish framed ownership, and resume exact saved parent+updated runtime
once.156 PC1 handoff now generic. Lower return total, cursor theorem assumes
successful finish; locals balanced/no private continuation. Next completion domain/
native transport + generic singleton undef lease release (keep other aliases or
tombstone last) to native Valid; final fixture certificate still pending removal.
ScalarFinalizationExit proves singleton cleared-parent drop total→Owned/Domain/
NativeAlignment/full native Valid; one actual holder removed, same undef under
surviving alias or tombstone at last, events/caller/sidecars preserved. Generic
no-private completion now transports Domain/Native.156 final native Valid derives
through those and exit; final closed certificate removed. Initial supported
Domain/phase remain fixture facts. Next frame existing argument-local unwind,
then source structural151 join and measured view switching; general scalar refs/
parent argument construction, multi-target dispatch and native parallel remain.
Framed local entry/exit/finite unwind now reuse existing core parameterized by
ancestor roots (old [] corollaries). No-private child return/actual finish/resume
no longer require balanced argument locals. Generic Domain/Native transport goes
through real unwind. New157 independent local child argument/clear/return + VM
pause/resume derives both returns/nativeValid via generic laws, elaborated compare.
Next structural151 current-sequence/displaced-cell ownership + actual child
callback, then measured persistent view switching. Ancestor private retirement,
general scalar references/parent args/generations and native parallel remain.
StructuralArrayLifetime now joins one retained A authoritative optional-cell
sequence/tagged frames/owning cleanup queue with actual B dispatcher+existing VM
cursor over one heap. B canonical holds B label only, no A shadow.151+158 now
elaborated comparisons incl real D, push, shifted temp, holes, capture/refalias
multiplicity.23 boundaries all-Nat Owned+Domain/layout checked, not universal
structural opcode preservation. Generic alias/shift-queue/root-resolution/cleanup
shape laws checked; raw-root finalizer kernels factored once, Parent wrappers.
Clear queue reverse positions vs forward prefix splice corrected after review.
159 oracle-only: clearD c,b,a sees A length3 each; spliceD a,b,c sees3,3,0; end0.
Published-A law is executor/B-label-only, not arbitrary A-inspecting callbacks.
Next reachable invariant +publication/dequeue/B-call/return preservation, then
measured view selector; A lifecycle, peers, negative153/mutation159 fidelity open.
160 now independently checks pop/shift/splice/clear old-scalar weak0 vs referent
weak1 at ENTERED D, then0/0. Context.scalarObserver selected by actual slot+lookup
is nonowning, distinct from fresh D arg (1vs3); generic no-acquire law and16 actual
phase ownership certs. Layout observer bound allows tombstone, never requires
Some payload. Arena IDs nonreused; scalar generation reuse remains open. No159
outer-array callback-shape claim follows. Next general structural preservation.
Structural publication now has generic pop/splice/clear exact sequence/queue
and relative ownership laws; sparse resolved leave includes positive holes and
saved=outgoing. Actual ready cleanup step preserves FramedOwnership through real
detach/dispatch/start, both noncallback and last-B entry. Accounted projects the
sole runtime; four160 entries instantiate it from queued ownership. Requires
successful step, inactive input and empty callback internals; no totality or full
Domain/layout/phase/body/finish invariant claim. Arbitrary cfg.callback may not
finish. Next fresh entry/push + reachable phase contract and callback transport;
159 outer-visible staging and153 unresolved negative selectors remain open.
Native ordinary-view experiment is formal/experiments/retained_views.rs,
standalone std Rust, single-worker Rc nodes/cells + COW Arc string backing.
Five tests include6000 independent map/stack operations and weak-only registry;
54 selector configs and18 full restoration memory sweeps are recorded. Selection
is descriptor/address selection, not scheduler resume. No parallel/DESTROY/array
or Lean backend-refinement claim. Complete local restoration can retain one
private node tree per task despite equal cells/empty frames; second sweep stable,
retirement frees all. Keep this cost visible; never restore a stale whole root.
Fresh structural text entry/push now preserve relative ownership through shared
framed_text_cell_publication kernel; existing argument local reuses it. Actual
slot/frame deltas, append+acquire shape and same active phase are premises
proved by callers. Fresh arena ID absent from all structural/native owning roots,
including frames/queues. Nonowning observers still require allocated-ID bound,
not occupancy. Next Domain/layout/ready-running phase + callback transport;
source coverage and totality have not broadened.
FramedWellFormed is now the single callback phase/history/capability contract;
old WellFormed is retained=[] specialization. Actual start/pause/resume generic;
body tick derives phase from selected operation postconditions. Structural
observe/clear default-code body now preserves full framed boundary; no fake
Parent records. Input boundary is assumed, not yet derived from generic dequeue.
Next admitted ready→entry and no-private finish→ready, carry code=cfg.callback,
Layout in both modes, allocated observer bounds and actual captured A identity.
Layout alone does not imply A=cfg.outer. Current strict1641/357/64/48 passes.
No-private framed return now exports Owned/Domain/Native/Aligned/inactive plus
history/frontier/registration after actual arg-local unwind. Actual finish tick
preserves FramedWellFormed. Successful default callback schedules preserve full
boundary + exact code + waitingnone across pause/resume/body/finish. Body kernel
exports actual Context; old public API projects. Next one structural Execution
invariant: establish entry from admitted ready, translate done+Aligned to ready,
retain ordered nonempty tail (ready != guest-quiescent), Layout/observer/code/
capturedA. Two-element tail witness should continue cleanup after childreturn.
Structural Execution now has one Valid sum: Ready inactive+Aligned+Owned+Domain+
Native/history/registration/Layout (queue may nonempty), Running full framed
boundary+codecfg+waitingnone+Layout. Actual done callbackstep ->Ready keepswhole
context; guestquiescent iffqueueempty. Two-tail example actual splice->D->pause/
resume/finish->ready[3,4]->[4]->[] derives ownership generically. Initial phase/
Domain and returnedLayout still fixture proofs; lasttwo drops Accounted only.
Running schedule wrapper explicitly assumes postLayout. Next generic Ready
entry/normal dequeue capability/phase/Layout bridge. Avoid claiming whole Valid
preservation until those assumptions are derived. Explicit List.mem_cons_self
avoids Nat ordered-BEq's Classical.choice in singleton publication membership.
Actual ready cleanup step now preserves full Valid in both outcomes, deriving
Domain/native/ticket/history/registration/code/Layout from Ready through real
scalar detach, owner decrement, beginEpisode and start. DetachedInventory is
counted/coherent storage+capabilities while outgoing value awaits dispatch;
never label that owner-debt prefix balanced Ready. Shared erasure uses these
minimal premises; old Framed APIs project. Two-tail full entry and both ready
releases now generic, and four160 fullRunning entries derive from queuedReady.
InputReady admission is fixture evidence, not postcallbackphase certificates.
ReturnedLayout remains supplied: next prove callback child subset + nonshrinking
arena, transport Layout and remove that premise, then actualstep/drive Valid.
Current strict1672/366/64/48 passes; source guest publication→Ready and termination
are separate. Native experimental evidence remains singleworker only.
Full default cleanup preservation now composes actual Ready dequeue, registered
observe/clear/finish, no-private return and resumed tail. New Footprint kernels
preserve arena length and reduce child roles, transporting Layout/expiredobserver
bounds without endpoint assumptions. All successful steps/driveprefixes and
pause/resume callback schedules preserve full Valid/Running for exact defaultcode.
Queue example returnedLayout fixture removed; allfour160 completeReady derives
from realdrive. Next total finite finish from Ready (notarbitrary Valid Running:
maypaused, badPC/end ormissingargs), <=5steps/head, then guestpublication→Ready.
Strict1685/372/64/48 passes. General guest callbacks/graphs/peers/153/159 stayopen.
Finite actualfinish now total from admitted Ready+exactdefaultcode. Sharedpositive
admitted detachment gives scalar vsobject counts separately; liveemptybegin and
actualstart give FreshEntry PC0/unpaused/unfinished/nonemptyargs. Actualthree
instructions+handoff Ready, tailstrictlyshorter; drivefuelcomposes/idles atquiet.
<=5 outersteps/queuedholder (one fornoncallback); no primitive/time bound because
instruction-internal argument/canonical cleanup canloop. Existingfinishfuel enough.
No fairness orprogressforarbitrarypaused/badPC Running/generalguestDESTROY. Four160
finalReady now usesfinishTotal ratherthanliteraldrivertrace. Next single admitted
guest-command publication→Ready then totaldrain; capture/drop/native sharing/source
coverage mustremain explicit. Strict1699/375/64/48 passes, Astra accepted.
