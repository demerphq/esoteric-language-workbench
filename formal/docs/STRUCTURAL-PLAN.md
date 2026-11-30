# Authoritative structural array storage

This chapter records acceptance evidence, a new bounded structural adapter and
remaining design constraints. The original MixedLifetime executor admits only
length-preserving local replacement and restores its selected private view
before releasing a frame owner. Its canonical inventory and disposable private
view cannot be generalized to arbitrary structural mutation without redesign.
The new adapter below uses an actual authoritative sequence and shared arena;
universal preservation for all its structural commands is not yet established.

## Observations that separate plausible designs

Probe 151 checks ordinary Perl 5.44.0 independently:

- Void splice destroys the removed last-owned child immediately even when a
  second scalar still references the containing array.
- Push inside an element local survives cleanup: a,b,c becomes a,b,c,d.
- Localizing index 1, shifting, then leaving yields temp,saved. Void pop then
  destroys saved immediately, while temp remains at position 0.
- Clearing the array under positive index 2 localization recreates length 3,
  holes at 0 and 1, and the original value at position 2.

The shifted case rejects restoring the original sequence wholesale. Its final
pop rejects retaining the old saved value in a hidden owning canonical slot.
Restoration changes the current target selected by the captured signed index;
it does not necessarily remove the original temporary from its moved position.
A stable position identifier alone therefore cannot implement restoration.

## Shape and lifetime are distinct observations

Probe 153 records a version-specific ordinary Perl 5.44.0 boundary. Clearing an
array during positive index-1 localization restores length 2 and retains the
saved object until the array is cleared again. Under negative index -2 local,
cleanup leaves length 0 without a warning or exception. The weak observer of
the saved object nevertheless remains live after array clearing, lexical exit
and END. Its destructor runs during shutdown.

This is an observed quirk/open fidelity question. It is not evidence that
normal local semantics require an unbounded hidden owner, nor permission to
silently destroy the value at pop while claiming exact 5.44 equivalence.
The provider must record restored shape and saved-value retention separately.
The existing fixed-shape totality theorem does not cover either extension or
this negative out-of-range case.

## Required architectural extension

Use an authoritative current sequence for ordinary structural edits, explicit
local exceptions and one tagged restoration ledger. Avoid an owning stale base
that can retain deleted guest values. Distinguish object identity, scalar-cell
identity, signed restoration selectors and physical sequence-node identity.
When structural edits move a temporary, it can remain a live array element
after its local frame has been consumed. Saved-cell holders transfer into the
actual restored position; escaped aliases retain the same scalar identity.

Task/object associations must have an explicit policy for ordinary shared
edits, inherited selections and retirement. A per-task private root is not
allowed to lose sequential pushes when its final local exits. A shared base
must not accidentally own obsolete values merely to supply inheritance.
Peer visibility/conflicts require a stated async policy and checked interleaved
examples; ordinary Perl supplies the single-task constraints, not that policy.

Compressed persistent nodes are a possible storage refinement. Root aliases
may retain one physical node without acquiring every descendant cell again.
Prove equivalence of live scalar cells to logical reachability, not equality
of physical support counts to per-view root multiplicities. Count each occupied
scalar's strong payload once, independently of how many views or aliases can
reach it. Charge path copying and reclamation to mutations/retirement; switching
still selects an existing context. No cheap-spawn or native parallel claim
follows until this refinement and its synchronization protocol are checked.

## Acceptance before widening the claim

Add actual holes, extension and deletion/restoration actions; prove their holder
and payload transfers against the common scalar arena. Compose object-valued
child release with the actual finalizer protocol. Compare the shifted temporary,
last-owned removed child, escaped saved cell and nested mixed-frame cases.
Separate any explicitly chosen departure from the observed negative-index
retention quirk. Preserve the old fixed-shape theorem as a precise subset.

## First connected graph gate: a blessed outgoing scalar

Astra's graph review identified a smaller extension than replacing the whole
joined executor. Probe 155 records ordinary Perl's blessed scalar identity:
a lexical scalar remains alive and blessed after its explicit reference is
released; overwriting its value preserves the scalar identity and DESTROY sees
the changed value at lexical exit. When it contains a child reference, the
parent destructor can clear that value. The child destructor runs inside the
parent callback, while a weak reference to the parent still resolves.

Probe 156 puts this at an actual local hash-entry pop. Its temporary scalar
contains a blessed ARRAY and is itself blessed via a scalar reference. Pop
restores the original hash binding before parent DESTROY reads that binding.
The parent reads its still-present ARRAY value and clears it, invoking the
child destructor. The child sees the parent weak reference alive. Parent
resumes once, sees the child weak reference expired, then returns. Finally
both weak references are expired and the original binding remains restored.
Both probes are currently oracle-only, not a checked graph executor.

The next graph extension should intercept the existing actual last scalar-holder
release before tombstoning a blessed cell. Retain the cell's payload through its
own callback. Distinguish scalar-cell targets from ARRAY targets, and account
for references to scalar cells in the same cell-holder ledger as lexical,
container-position, saved-frame and continuation holdings. A second scalar
alias must not duplicate its one stored outgoing ARRAY owner. The unblessed
branch must refine today's HolderDetach behavior.

Automatic dispatch suppression must be per target/episode, not a global flag.
The nested child callback needs a continuation that resumes the parent cursor
once, preserving the parent's retained scalar, actual argument aliases, read-only
permissions and weak liveness. Parent payload overwrite must publish undef
before releasing the child edge, but must not erase the parent scalar merely
because the last ordinary binding disappeared. Weak observers do not retain
either target. This gate requires neither XS layout nor a cycle collector, but
is not yet a design for arbitrary cyclic graphs or concurrent finalization.

## Checked scalar-entry boundary

ScalarFinalizationEntry now intercepts the actual hash restoration's outgoing
scalar release. It reuses prepareHashExit, restores the original binding first,
and, for a blessed scalar at exactly one holder, transfers that holder into an
explicit Phase.lease instead of tombstoning. The actual payload stays occupied
and contributes its child owner exactly once. Generic ownership counts native
roots plus that lease. The unblessed branch exactly refines native detach and
returns any detached payload debt; it does not yet dispatch that payload or
prove full unblessed leave equivalence. Blessed nonfinal release also uses the
existing kernel. No new root is hidden in guest captures.

The connected example uses actual strong-valued hash entry, source undef and
hash pop. It restores original before exposing cell 5 and its sole live ARRAY
child to parent execution. Native validity before entry and phase ownership
are derived from generic preservation laws. This is the entry of probe 156,
not execution of its nested callbacks. Blessing remains an input predicate;
ordinary scalar-reference construction, generation-sensitive scalar weak refs
and blessing updates are not implemented by this phase.

Astra accepted entry and recommended one concrete suspended-parent frame whose
roots are projected into a parameterized child ownership boundary. Store that
frame once and update one shared heap. A child return restores the saved parent
instruction and an ancestor-relative boundary; native reentry is the empty-
ancestor case. The lease is on the blessed target scalar. It is distinct from
Perl's fresh readonly argument cell containing a reference to that scalar.
Before allocating that argument, specify whether the lease moves into its one
outgoing edge or remains an explicit runtime pin, without double charging it.

## Connected parent store, child execution and both returns

The parent frame now stores identity, scalar target, releasing task and saved
instruction once; ancestorRoots is a pure projection. Nested stores these
frames plus the existing child cursor, whose runtime contains the only shared
heap. FramedOwnership counts projected ancestors and current child/native roots;
its empty specialization is the previous Ownership API. The generic entry
bridge preserves an existing runtime's sidecars instead of constructing a new
runtime and losing prior readonly identities, ticket history or observers.

ScalarFinalizationDispatch publishes undef in the actual parent scalar before
passing the old ARRAY reference to the existing dispatcher. Generic successful
child entry preserves ancestor-relative ownership, using the generalized actual
callback-entry theorem. startChild consumes the registration marker and saves
the instruction after the store. The parent opcode also preserves a successful
store when another owner prevents child dispatch: it advances the parent with
the updated runtime instead of returning a failed child-start result.

The concrete execution now runs the child observe/clear/finish cursor, including
pause/resume, consumes completed child control into the saved parent instruction
once, and drops the cleared parent's target lease on return. A six-step outer
program runs through both returns. The completed child has a closed all-Nat
framed ownership certificate; final parent return has native Valid. A second
control keeps a different ARRAY owner and continues the parent without dispatch.

Probe 156 now has an executable source-elaborated comparison. Scalar and ARRAY
weak observers derive from the actual outgoing lvalue and loaded ARRAY identity;
observations read actual current payload occupancy, object registry and restored
binding at the checked states. The prepared parent body is `clear child; return`.
This does not model the parent's fresh readonly argument cell, ordinary scalar
reference construction, generation-sensitive scalar weak refs, arbitrary guest
methods, general nested graphs or exception handling. Scalar parent identities
and ARRAY tickets belong to distinct target kinds; coincident numeric fixture
IDs are not one shared automatic episode. Generic no-private framed return and
default callback body preservation now follow below; arbitrary guest methods
and ancestor private retirement remain outside those results.

## Retained outer array with actual child finalization

StructuralArrayLifetime now implements one retained outer ARRAY A over the
existing shared arena and a tracked ARRAY child B. A has one authoritative
optional-cell sequence, captured identity, tagged restoration frames and an
explicit queue of outgoing scalar holders. B's canonical sequence holds only
B's own plain fields, including the label its destructor observes. There is
no owning shadow canonical sequence for A. Strong B payloads in A cells own B
once per occupied scalar, irrespective of aliases to A or its scalar cells.

Local entry moves the selected holder into the saved frame and publishes one
fresh temporary. Shift/splice/pop publish their actual current sequence and
queue the removed positions. Local exit resolves its captured signed selector
against that current sequence and releases its actual displaced occupant.
Positive restoration can append real holes before reinstalling the saved cell.
Queued references are continuation holders: they remain counted while earlier
releases invoke callbacks. A callback execution stores the outer context once
and the existing child cursor/runtime once, with one shared heap. The common
no-private finalizer contracts are factored over projected roots; scalar-parent
interfaces remain corollaries.

Probe151 now has an elaborated comparison through the real child dispatcher,
including D(removed), D(saved), surviving tail push and positive-hole restoration.
The decisive shift trace restores [temp,saved]; pop dispatches saved, returns
with temp intact, and clears the child weak identity. Probe158 separately checks
an escaped element reference and experimental reference aliasing of two array
positions to the same scalar. The last actual scalar holder controls destruction;
two aliased positions do not duplicate that scalar's one stored B owner.

Twenty-three actual boundaries have all-Nat exact ownership certificates plus
admitted child-domain, A/B separation, retained A, captured frame-target and
outer-vs-B-child role checks. These include publication queues and callback
entry. Generic laws establish alias invariance, transfer of the shifted head
into the queue, retained-root resolution and preservation of the published
shape/stack/object/alias count through actual cleanup steps and finite prefixes.
Generic publication laws now also cover actual pop, prefix splice and clear
for arbitrary slot lists, including holes and repeated scalar IDs. Their
conclusions expose the exact published sequence and ordered cleanup queue,
and preserve every holder's multiplicity and full relative ownership on the
unchanged heap. Empty pop is an unchanged successful operation. These laws
transport ownership; they do not execute or verify the subsequent releases.

These publication results alone are not universal structural-command preservation.
The full default cleanup execution invariant is proved below. Publishing guest
edits into Ready, beyond their ownership projections, remains separate.

Resolved restoration now has a generic sparse-array ownership law. The saved
frame holder moves into the current numeric position; its actual outgoing
scalar moves into the cleanup queue. The proof permits identical saved and
outgoing IDs and positive-index extension through holes. The actual leave
theorem exports the resulting sequence, popped stack and precise queue, then
preserves relative ownership. Selector resolution remains a premise, so the
negative out-of-range behavior in153 is still outside this result.

Dequeue has an exact one-head holder-debt law and preserves the ordered tail.
Every child tick and child-to-caller return preserves the entire outer context,
including that queue.

## Actual dequeue preserves shared-heap ownership

The generic ready-step proof now follows the actual `dropCell`, dispatcher and
mode selection into the existing callback cursor. Scalar detachment removes
exactly one holder; only a detached strong payload removes an object owner.
If a callback begins, the real last-owner decrement and fresh argument
publication reestablish relative ownership with the untouched queue tail still
retained. Otherwise the dispatcher preserves referent liveness and the updated
arena has exact ownership without a callback. Holes and duplicate scalar IDs
remain covered by the projected root inventory.

The proof assumes a successful step from an inactive runtime with no invocation,
argument entries or argument-local frames. Its `Accounted` predicate projects
the sole runtime in the actual ready/callback execution mode. All four probe160
removals now also derive callback-entry ownership from their queued states
through this generic theorem, alongside the existing boundary certificates.

This is successful-step ownership preservation, not total execution or the full
reachable-state invariant. Domain, layout and phase alignment must still be
transported through release and admitted callback bodies/finish. Arbitrary
configured callback code can be empty or unable to finish; eventual completion
needs a terminating admitted program contract. None of these laws settle159's
outer-shape observations.

## Fresh local entry and push

Successful actual text-local entry and push now preserve relative ownership.
Both use one shared text-allocation theorem: append exactly one occupied scalar,
acquire its one holder and derive the added occurrence from the operation's
actual root publication. Existing argument-local rebinding uses the same kernel.
Entry moves the selected old scalar into the real saved frame; the new holder
belongs to the fresh text scalar, without duplicating the old payload owner.

Coherent occupancy and exact counts also prove that the next arena ID occurs
in none of the current structural or native roots, including pending frames
and cleanup queues. The allocation cannot collide with a frame-only retained
scalar. This is a freshness theorem about owners; weak observers remain subject
to their separate allocated-ID bound and may point at tombstones. Domain,
observer-bound and phase preservation still belong to the reachable invariant.

## One callback phase contract with retained structural roots

`FramedWellFormed` now carries the existing ownership, domain, native alignment,
ticket/retirement alignment, history, instruction-position and registration
contract with an explicit retained-root projection. Ordinary `WellFormed` is
its empty-root specialization. Real registration, pause and resume preserve this
contract; no second callback phase definition or mutable root ledger is added.

The generic body-tick proof derives cursor metadata from the actual selected
instruction and its ownership/context/readonly/domain postconditions. Existing
ordinary body proofs use its empty specialization. The structural chapter
discharges those postconditions for actual observe and argument-clear operations,
using shared raw-root kernels rather than fabricated parent frames. Consequently,
successful nonfinish ticks of `[observe, clear, finish]` preserve the full framed
callback boundary with every queued outer scalar still retained.

The no-private finish bridge now follows actual argument-local unwind and
normal return, preserving relative ownership, domain, native alignment and
history while clearing internal callback roots. Actual finish ticks preserve
the framed cursor boundary. Every successful finite default-code schedule,
including pause/resume and finish, retains that boundary, exact registered code
and absence of private retirement. Body context is exported from the shared
tick kernel instead of reconstructing its queue/continuation facts separately.

The input callback boundary is now established generically from an admitted ready
dequeue. The structural execution contract carries registered code equality,
outer layout/observer bounds and the no-private continuation condition. It must
retain A's actual captured identity: layout currently separates it from B and
checks frame targets, but does not assert equality to `cfg.outer`.

## Ready cleanup and guest quiescence differ

`StructuralArrayExecutionInvariant.Valid` now matches the actual execution sum:
Ready has inactive, empty callback internals, exact ownership, domain/native
alignment, history, registration and outer layout; Running has the full framed
cursor boundary, registered code, no private retirement and current outer layout.
A completed child converts to Ready through the actual executor step with its
entire context and release tail unchanged. Ready does not require an empty
queue. Guest quiescence holds exactly when that queue is empty.

The new queue example starts with one tracked child and two plain scalar tail
elements. Real splice queues `[1,3,4]`; real dequeue enters the child with tail
`[3,4]`. After observe, pause, resume, clear and finish, actual return-to-ready
still owns `[3,4]` and is not quiescent. Subsequent actual releases produce `[4]`
and then `[]`, and only then permit quiescence. The single child event is neither
skipped nor replayed. Splice/dequeue ownership, callback execution, ready
conversion and subsequent release ownership derive from the generic laws.

The admitted ready input is a bounded fixture proof. Callback-entry phase/domain,
callback layout, ready conversion and both tail releases now derive from generic
laws. No returned-layout or post-entry phase certificate remains in this example.

## General ready dequeue establishes the actual next phase

`actual_ready_cleanup_step_preserves_the_full_execution_invariant` now covers
every successful dequeue from Ready, both immediate continuation and registered
child entry. The proof follows actual detachment, object dispatch and cursor
registration. No callback ticket, argument ownership or post-entry phase is
supplied as a fixture premise. Code registration preserves the supplied code
and shared arena, and publication appends a fresh latest ticket.

The detachment prefix deliberately has a weaker `DetachedInventory`: exact
scalar-holder counts, coherent storage, domain, native alignment, arena length
and outer layout. The outgoing value still awaits object dispatch, so object
counts are not assumed balanced against occupied cells at that transient point.
The shared domain-erasure kernel now takes exactly counted/coherent storage;
older framed-ownership callers remain specializations. Actual dispatch then
establishes either full Ready or full Running with the retained tail.

Arena bounds and reduced child roles transport the nonowning observer bound
without requiring an expired observer to resolve. The two-tail example now
derives entry phase/domain and both subsequent full ready invariants through
the generic theorem. Probe160 likewise derives all four full running entry
states from admitted queued inputs. Layout preservation across callback
body/finish is now generic as described below; guest publication to Ready and
successful execution versus termination remain distinct obligations.

## Full default cleanup preservation

`FramedFinalizationFootprint` proves that actual active argument clearing,
argument-local restoration and unwind preserve arena length and restoration
context. Actual no-private return preserves that length and introduces no new
child-cell roles. These footprint laws are separate from owner counts: they
justify bounds for nonowning observers and role separation after cells expire.

`StructuralArrayExecutionPreservation` composes those facts with the framed
callback contract. Every successful default callback tick preserves full Running,
including outer layout, allocated observer bounds, code and no-private identity.
Actual completed-child handoff recovers full Ready with its release tail.
Every successful structural step and finite driver prefix therefore preserves
full Valid from an admitted input, using exactly `[observe, clear, finish]`.
Successful callback schedules with pause/resume preserve the same full Running
contract. No admitted endpoint is assumed.

The two-tail execution now derives callback layout without a fixture premise.
All four probe160 removals derive complete Ready from their actual driver
traces, including expired scalar observers. Progress starts from Ready:
arbitrary Valid Running can legitimately be paused, at an unavailable
instruction, or outside a reachable default entry shape. Guest publication
to Ready remains separate; finite drain totality is now checked below.

## Finite default cleanup drains from Ready

`StructuralArrayCleanupTotality.actual_finish_is_total_from_admitted_ready`
proves that the actual convenience `finish` returns a full Ready state with an
empty queue. The input is admitted Ready and the exact default callback code.
No successful-execution or admitted endpoint premise remains in this theorem.

Queue membership supplies a positive scalar-holder count. The shared admitted
detachment kernel supplies the distinct object-reference count when a strong
payload detaches. Registry liveness and empty callback internals permit the real
episode allocation; actual registration provides PC0, an unpaused unfinished
cursor and nonempty arguments. Actual observe, clear and finish then succeed,
followed by one completed-cursor handoff. The tail retains full Ready and is
strictly shorter, so induction drains it. Driver-fuel composition and quiescent
idling show the existing convenience fuel is sufficient, including an empty
initial queue and unused extra fuel.

The bound is at most five outer executor steps per queued holder: dequeue,
three callback ticks and handoff; noncallback release uses one. This is not a
primitive-work or wall-clock bound. Argument/local cleanup and canonical-field
retirement can perform internal loops within an instruction. No scheduling
fairness is assumed inside the synchronous driver, and paused arbitrary cursors
or nonterminating general guest destructors have no progress claim here.

All four probe160 final ready-state proofs now use actual finish totality and
the returned state identity, rather than a hardcoded successful driver trace.
The guest-command composition is now checked below without broadening
structural or callback fidelity.

## Guest publication and finite admitted programs

`StructuralArrayGuestPublication` joins nine tagged commands to the actual
operations: text localization/push, resolved restoration, shift/pop/prefix
splice/clear, outer aliasing and scalar observation. Every successful guest
publication preserves full Ready. Common lifting kernels derive layout from
actual root-count deltas, frame/identity facts and arena bounds; they do not
assume the endpoint layout. Allocation introduces one fresh plain scalar;
heap-preserving edits transfer the existing actual holders.

Publication support can still fail for an unsupported source shape/selector or
for an attempt to run guest work before queued cleanup drains. Such `none`
results are model boundaries, not synthesized Perl exceptions. The command set
does not include the separate scalar capture/drop APIs, arbitrary lvalues,
tied/magical operations or a textual source parser.

Successful publication now has total valid cleanup. `AdmittedProgram` checks
dynamic execution-dependent guest publication support at each successive
post-cleanup state. Its definition does not require cleanup success or an
admitted endpoint; totality follows independently from published Ready. It is
not a syntax-only admission checker or a proof that every Perl program is
supported. Every finite admitted program from quiescent Ready returns quiescent
Ready with the exact default callback.

The localize-index1, shift, leave and pop program now reaches the existing
probe151-compared state through those generic theorems. Only its initial
language heap is admitted by a fixture. All later publication/cleanup states
derive Ready without queued-input or callback endpoint certificates.

The next architecture experiment concerns two admitted task views and shared
scalar mutation during a suspended local. STRUCTURAL-VIEW-POLICY records SV1
as a proposed versioned experiment, preserving the distinction between task
structure and scalar identity without choosing default cross-task semantics.

## Clear ordering and callback-visible shape remain distinct

Review found a source-visible release-order distinction and corrected the
adapter: whole clear queues positions high-to-low, while void prefix splice
queues them low-to-high. Holes contribute no scalar holder. The independent
probe159 records a separate ordinary5.44 observation through a surviving alias
of A. With three distinct children, clear prints D(c)/3 D(b)/3 D(a)/3, followed
by length0. Prefix splice prints D(a)/3 D(b)/3 D(c)/0, followed by length0.
The numbers are the outer length seen inside each destructor. These observations
are retained without inferring interpreter implementation mechanisms.

The adapter currently publishes A's changed sequence before processing its
queue; its admitted destructor body observes B's own label. The generic frozen-
published-shape law describes that executor. It does not prove ordinary Perl
equivalence for arbitrary destructors inspecting A during clear or splice.
Probe159 remains oracle-only and this mutation-staging contract remains open;
no silent architectural departure or unsupported callback is counted as fidelity.
The retained A contract also does not prove A finalization, general object
graphs, peer conflict/rebase, native synchronization or persistent-node costs.

## Removed scalar weak identity differs from its referent

Probe160 independently checks pop, shift, void splice and whole-array clear
with one blessed child. A weak reference to the actual element scalar is gone
when B's destructor begins, while a separate weak reference to B remains live.
Both are gone after the callback returns. This supports scalar detachment
before referent finalization; B's fresh readonly argument is a different scalar.

The structural context now stores a nonowning scalar observer selected by an
actual current-index lookup. Its generic observation law preserves the runtime
and holder inventory and records the selected scalar. The four executable
removals retain observer1 while callback entry creates argument3; actual entered
and completed states produce0/1 then0/0, matching the elaborated comparison.
Their sixteen watched/queued/entered/finished boundaries have exact all-Nat
ownership certificates and admitted outer layout. The observer bound permits
an allocated-but-tombstoned ID: weak observers do not require occupied cells.
IDs are never reused in this arena layer; generation-sensitive scalar-ID reuse
remains a native allocator obligation. This control does not settle159's outer
array observations inside arbitrary callbacks.

## Discriminating length and negative-selector observations

Probes161-163 narrow these boundaries using independently authored Perl5.44
programs. They remain oracle observations, not executable Lean comparisons.
Probe161 varies one blessed child among ordinary fillers at positions0-2,
clear versus prefix lengths1-3, and an independent surviving strong value copy.
Clear's immediate destructor always sees old length3. Prefix removal shows:

| Removed prefix | Child at0 | Child at1 | Child at2 |
|---|---|---|---|
| 1 | new length2 | survives operation | survives operation |
| 2 | old length3 | new length1 | survives operation |
| 3 | old length3 | old length3 | new length0 |

With an independent owner, finalization occurs after removal, and sees the new
current length. Probe163 repeats the position distinction with every other
slot a hole: removing prefix2 with child at0 still observes3, even though the
last occupied removed cell is that child. The boundary concerns the last
physical removed position, not the last queued holder. Astra independently
confirmed this distinction with a surviving sentinel and a hole immediately
after the child. No interpreter mechanism is inferred.

The next bounded length contract should derive nonowning per-release markers
from actual physical positions at publication, before filtering holes. Carry
these with the existing execution, preserving the active callback's marker
through its ticks/return. Sample length at actual callback entry; expire the
operation metadata at completion so delayed destruction sees ordinary current
length. Do not retain an obsolete owning A sequence, count a hole as a holder,
or infer position from scalar-ID equality. Element traversal, mutation and
reentrant local access during these stages remain separate fidelity gates.

Probe162 crosses saved negative distances1-3 with post-edit lengths0-4 and
normal/exceptional scope exit. If the new length is at least the saved distance,
restoration uses index `length - distance`, and a later clear releases the
restored object. Below that threshold, the array remains its edited shape but
the saved object's weak observer stays live after clear, lexical exit and END.
Both exit modes agree. The probe explicitly excludes global-destruction event
ordering. It establishes retention through END, not a hidden-frame mechanism or
an approved alternative lifetime policy. The model's unsupported negative exit
must remain a stated boundary until an explicit versioned policy is chosen.

## Checked length-only staging adapter

`StructuralArrayLengthStaging` now implements that bounded contract alongside
the existing one-task structural executor. Publication invokes actual clear or
prefix splice and derives nonowning boolean markers from the source physical
positions. Whole clear uses old-length markers throughout. For prefix splice,
generic laws show that every occupied position before a nonempty physical suffix
contributes an old-length marker; only an occupied final physical position
contributes the new-length marker. A trailing hole contributes
no holder or marker but prevents its predecessor being treated as final.
Repeated scalar IDs remain separate physical occurrences.

Each staged step delegates one actual release/tick/return to the existing
executor. A sample is appended only on a real ready-to-callback transition.
An existing callback preserves the current marker, sampled history and visible
length through body ticks and return; pause/resume preserve this metadata too.
No scalar IDs are retained in the marker list. Ownership continues to use only
the original context queue, native roots and actual runtime. Every successful
step projects to that executor and preserves its full default invariant.

Marker-count alignment is derived at successful publication and maintained by
the constructive lift of every actual driver prefix. Count alignment alone is
not a length-fidelity invariant for arbitrarily fabricated marker values: the
physical ordering contract applies to published plans and their reachable
transitions. Actual source Ready publication has total staged cleanup on the
same runtime. Successful staged finish marks completion and exposes ordinary
current length. Raw underlying quiescence alone does not mark completion,
including an exactly exhausted fuel boundary.

The sparse one-child controls derive initial Ready, then all prefix/clear
endpoint validity through these general laws. Subsequent actual clears derive
validity from the completed prefix, including the child that survived removal.
The rendered nine-case probe163 output matches independent Perl5.44 evidence.
This comparison observes current post-operation shapes, stored weak liveness
and length sampled at actual finalizer entry. It adds neither an old owning
shape nor an arbitrary callback element-access contract.

The original three-child159 trace, independent-owner161 controls, callback
element traversal/mutation, reentrant locals during mutation, aggregate lifetime
and multi-task stage transport remain separate obligations. The main structural
adapter still publishes its logical sequence before cleanup; this wrapper
provides an explicit versioned length accessor rather than silently claiming
that sequence is the callback-visible contents of ordinary Perl.

## Independent-owner bridge

The next161 bridge now loads the selected array position and its actual strong
payload before acquiring an independent native copied value. It adds one object
owner in the selected task's real `copies` register, without another scalar
holder or a synthetic callback argument. Generic framed ownership and full Ready
preservation are checked for this acquisition, including ambient peer roots.
This is bounded strong-reference copying, not a complete source assignment API.

A generic inactive value dispatcher now balances an actual removed independent
owner against the current object counter. It supports both nonfinal decrement
and real last-owner callback entry. Removing the actual head of native `copies`
derives its ownership debt and preserves full framed ownership after successful
dispatch. The transient removed-value state is not incorrectly labeled balanced
before dispatch. No ghost value is counted as an occupied scalar or extra root.

The new structural copy-drop adapter still needs full phase/domain establishment
and bounded callback completion before composing the161 delayed-destructor
comparison. Ownership alone does not settle that boundary. The existing163
comparison remains the only staged executable oracle addition so far.

Full copy-drop phase establishment and completion now check. A successful
actual drop from Ready yields either immediate Ready or a newly registered
callback with its fresh entry state, supported domain, layout and exact
ownership. Both keep the entire outer context. Successful publication has
total default cleanup: the callback returns in four actual steps and the
driver's remaining two units idle after quiescence. This does not make empty
or unsupported copied-value registers droppable. Next sample ordinary current
length at that actual independent callback entry and compose the161 intervals.

The completed-release observer now checks both staged completion and actual
quiescence, then invokes the native copy drop once. It samples length from the
actual returned callback context only if a callback is entered; it does not
consult the preceding mutation's old-length marker. A generic theorem derives
total default cleanup and full Ready from actual drop support and the prior
Valid boundary. The runtime's full event history remains intact; each observer
interval reports only its own samples.

Probe161's24 cases now compare to independently rendered Lean output: clear or
prefix1-3, child positions0-2 and independent-owner absent/present. Source copy
loads the actual selected child scalar. Initial heaps are admitted once;
mutation, held release and subsequent clear derive their endpoints through the
generic laws. A removed child waits for the copy's actual release and observes
the new length. A child still in the array survives copy release and dies under
the later clear's own length plan. Post-operation contents load actual scalars,
and weak observation follows the selected task's real lexical binding before
consulting the stored weak handle's registry. Probe159's three independent
objects, callback element access and162 retention remain outside this result.

## Versioned underflow provider plan

Probe164 observes the actual writable scalar identity behind162's retention.
Both a weakened reference to the original element scalar and a separate weak
referent survive scope restoration and lexical array exit. Writing undef
through that weak scalar alias after lexical exit immediately destroys the
referent; the scalar observer remains live through END. Normal and exceptional
exit agree. The probe explicitly weakens both global observer storages and
does not record global-destruction ordering. Astra independently reproduced
these cases before this probe was authored.

The proposed observational5.44 policy transfers the actual saved scalar holder
from an underflowed negative frame to an explicit owning retention carrier.
It does not copy the scalar value or its referent. The carrier lives outside
the outer array access context and remains alive through the bounded END
observation. It preserves duplicate occurrences, ordinary writes and weak
identity. Popping only the selected frame must let older frames continue to
unwind. Successful positive and in-range negative restoration keep the current
provider; the explicit unsupported policy remains available independently.

This is an opt-in versioned study provider, not an inference about interpreter
internals or a default language-policy decision. Originally admitted existing
negative selectors, positive saved distance and current length below that
distance delimit its scope. Transfer changes no shape, payload, target count,
registry or events; one holder moves from the frame to the carrier. Carrier
size may grow with unresolved occurrences and is a real memory cost. Constant
work transfer does not imply bounded total retention. No final release point
or destruction order after END is assumed. Forgetting an empty outer access
context must not be described as a general proof of aggregate finalization.

## Checked retention carrier and older-scope composition

The optional `observed544` provider now checks the captured negative head,
transfers its saved scalar occurrence to a carrier outside the optional outer
context and pops only that frame. Generic laws preserve every holder count and
full ownership/domain/phase/layout validity with the entire runtime unchanged.
The explicit unsupported option remains distinct. Ordinary resolved restoration
continues through the existing provider. Every successful policy leave has
total default cleanup; every guest `.leave`, including nested and older exits,
routes through the selected policy.

The carrier's saved cells remain actual occupied scalars by the ownership
invariant. Forgetting an empty outer access context preserves the carrier,
runtime, weak observer and full validity. This supplies bounded survival through
the END observation independently of A access, without claiming A destruction
or a release rule after END. A source-valid runtime need not prove that an
arbitrarily hand-built frame originated from a successful entry; the witness
below establishes that provenance with actual local operations.

Probe165 now compares to a rendered construction with actual positive outer
entry, existing negative inner entry, body clear, underflow transfer, older
positive restoration, later clear and empty-context forgetting. The older
frame restores its actual saved scalar containing `a`; the retained scalar and
referent survive outside the access context. Endpoints derive through generic
publication/cleanup laws from an admitted initial heap. Nonexit transport takes
an actual arena-length monotonicity footprint to preserve weak-observer bounds;
the examples discharge it at their real publications, without assuming endpoint
validity. The END line projects the retained state, not an END interpreter or
global-destruction schedule. Probes162/164 still need their separate comparisons,
including writes through the retained scalar after lexical exit.

Native default callback progress is now factored independently of an outer
ARRAY. `FramedDefaultCallback` uses the actual cursor, arbitrary real retained
roots, exact observe/clear/finish code and fresh unpaused PC0 entry. It proves
three actual ticks, full framed preservation and arena/role/task footprints.
The structural adapter reuses those ticks and supplies its own fourth handoff;
its public proof helpers remain compatibility wrappers. No VM algorithm changed,
and arbitrary paused cursors or general guest destructors gain no termination
claim. This permits the forthcoming retained-scalar write to run the same
finalizer after the access context is absent, without inventing another A.

## Checked post-exit write through the retained scalar

`RetainedScalarWrite` now loads the actual weak scalar observer, checks native
writability and installs undef into that same occupied cell before dispatching
its actual outgoing payload. The carrier's holder occurrences stay unchanged.
The outgoing payload is transient ownership debt, not an extra independent
owner. The native callback uses only real carrier roots after outer=None.

Generic laws establish full framed callback entry, preserve the supported
payload domain and derive total completion for the exact default callback.
No arbitrary destructor termination or general scalar-reference source API is
claimed. Actual weak lookup is authority to access this admitted scalar, not
an additional owner; readonly rejection remains part of publication.

Probe164 now compares all four normal/throw and write/no-write observations.
The examples derive source validity from actual entry, clear, policy leave and
empty-context forgetting, then derive write completion through the generic
native laws. Expanded intermediate checks see the same scalar already undef
while the actual ticket is active and the object weak reference is still live.
After completion the scalar weak reference remains live, the object weak
reference expires and exactly one destructor event was emitted. A second undef
write preserves full validity and emits no second event. No-write controls
retain both weak identities. Finite example snapshots are irreducible to keep
elaboration bounded; this does not change execution or bypass proof checking.
Normal and throwing fixtures share an admitted restoration tail, rather than
implementing general exception routing. END projects retained states and says
nothing about subsequent global destruction. Probe162 thresholds remain next.

## Checked negative restoration threshold matrix

Probe162 now compares all30 cases: existing saved negative distances1-3,
post-edit lengths0-4 and normal/throw labels. Actual local entry captures the
original child scalar; actual clear and fresh text pushes construct each body
shape. Policy-routed leave either transfers its saved holder to the observed544
carrier or uses ordinary restoration at current length minus distance.

The checked full cell-list equality preserves the body shape below threshold;
in resolved cases it changes only the selected position to the original saved
scalar ID. Every other filler ID stays unchanged. Before later clear no child
callback occurred. Actual later clear destroys only resolved saved referents,
with the actual label in its event; underflowed saved scalars and referents
survive forgetting the empty access context. Every endpoint derives full
validity from initial heaps through generic publication/cleanup laws, rather
than assuming an endpoint certificate.

The renderer reads actual shapes, payloads, stored weak binding and event
intervals. Source lengths have a finite type, so an unsupported length cannot
silently acquire another case label. Closed labels and irreducible snapshots
keep proof elaboration bounded. This is finite sequential5.44 evidence, not a
universal negative-selector/source theorem. Normal/throw labels share an
admitted restoration tail; END projects thirty separate terminal observations,
not one thirty-target heap or general END/global teardown execution. Astra-high
accepted the comparison. The next gate is a suspended finalizer requiring peer
execution, as described in WORKPLAN, before generalized multi-target teardown.
