# Completion plan for the async-local design framework

The user requested continued work through the outstanding obligations. This
plan tracks dependencies and acceptance evidence; a checked bounded example is
progress, not completion of the entire language. Ruperl remains paused. Work
continues in this branch, with Astra-high providing planning and proof review.

The scoped design-framework deliverable is assembled in DESIGN-FRAMEWORK.
The generic current-heap async kernel and real two-worker overlap gates now
pass. Astra-high reviewed the scoped framework against the finish criterion
and accepted it after the documented handoff corrections. The broad provider, source
and parallel-backend items below remain implementation/refinement gates, not
a claim of completed full Perl. Ruperl implementation stays paused.

## Original acceptance plan and remaining extension register

Join actual hash-entry cells and array elements in one scalar table, one object
registry/counter and one tagged stack. Hash frames retain saved cell identities;
array frames retain captured target identity, signed selector and saved cell.
Hash frames must not also count the saved cell's referent as a separate owner.
The containing lexical hash can initially remain explicitly retained.

Acceptance starts with the actual two-pop witness: an outer array local, an
inner hash-entry local and a write through an escaped original cell. The inner
pop restores the mutated cell while the array frame remains live. The outer
pop restores the captured array before final destruction. Check ownership at
both intermediate and final states, not just a matching output string.
Then establish preservation for the admitted command set, multiple tasks,
parent/hash teardown and object-valued children without permanent pins.

## Access and view lifetime

A loaded reference supplies identity; dereference selects the caller's view.
Admission, ordinary structural mutation and view retirement must jointly
preserve sequential source behavior. Temporary copies cannot silently discard
previous structural edits while another shared parent still owns the object.
Either maintain an explicit task/object association or define and verify a
source-compatible commit policy. Association child retention, cycles and final
reclamation require their own ownership accounting and costs.

Extend actual lvalue/RHS ordering, argument and topic aliases, weak copying,
whole aggregates, slices, holes, deletion, globs and special providers. Every
coverage row needs an observation, an elaboration/contract and its checked
scope; a generic provider interface alone does not discharge those instances.

## Effects and cleanup

Join callbacks to actual frame creation and a complete continuation-root
inventory. Prove interruption/cancellation contracts, reentrant destructor
observations, exception behavior and resurrection at real release points.
Preserve changes made before throws. Maintain one authoritative cleanup order
and retained unsupported suffix; do not replay callbacks on task switching.

## Native storage and parallel execution

Bound selector switching, keyed access, admission, allocation, restoration and
teardown separately. Replace specification list/task-function histories with
native data structures and test representative workloads. A constant-time
selector theorem does not establish cheap admission or whole-object cleanup.

Model atomic publication, ownership acquisition/release and weak upgrade on
parallel workers, including worker migration and finalization races. Explicitly
account for shared physical backing versus logical Perl owners. Define actor
transfer, sharing and fork policies independently of legacy Perl ithreads.

## Finish criterion

The final deliverable is an auditable design framework: a cohesive storage and
execution model, checked composition laws, explicit language-provider coverage,
sequential oracle evidence, parallel protocol contracts and justified cost
bounds/native evidence. List any remaining hypotheses honestly. Do not call
full Perl fidelity or native thread safety proved while the relevant coverage
rows or protocol obligations are still open.

## Current checked construction

All seven joined storage commands preserve full Valid for arbitrary finite
task counts. Reachable fixed-shape selectors preserve Safe, and admitted
programs from empty stacks can unwind their selected task completely. The
containing lexical HASH remains retained; ARRAY children remain nonstrong.

Finalizers enter at actual last frame release and use the common scalar arena
and counters. Invocation, argument and argument-local roots are explicit.
The real callback cursor retains its ticket, instruction position and roots
across pauses. All supported successful instructions and complete scheduler
traces preserve full WellFormed. Finish automatically performs finite actual
argument-local unwind, decides rescue after internal holder release, and
recovers native Valid. Cleanup runs within one tick and costs per pending frame.

Zero-owner retirement now preserves the actual post-callback guest state:
ordered events, surviving scalar payloads, captures, copies and task state,
except the required private view removal. Registry retirement, canonical
removal, unchanged arena length and native ownership are checked. This is a
suffix law, not whole passive-body equivalence to atomic cleanup.

## Provider and backend extension register

1. Generalize nested child body/return preservation under projected ancestor
   roots. The actual hash-pop/scalar-store/child-call/parent-resume execution
   now matches 156, with generic framed entry, invocation release and child
   completion when no private retirement is pending. Argument clearing now has
   generic totality, ownership/domain and phase preservation, including repeated
   aliases. Balanced no-private relative return/actual finish/resumption are
   now generic, as are domain/native transport and final singleton parent
   release back to native Valid. Framed argument-local unwind now removes the
   balanced-locals requirement through actual finish/resumption, including
   clear-while-local and pause in157. General body/private retirement remain.
   The structural adapter now has full default cleanup preservation. The independent
   ordinary-view Rust experiment measures retained descriptor selection and
   separates lookup/edit/retirement, while exposing lost path sharing after
   restoration; its backend refinement and storage improvements remain open;
   then add scalar argument-reference construction and generation-sensitive
   weak identity. Parent readonly argument creation is not in this witness.
2. Compare a passive complete callback with atomic cleanup modulo fresh dead
   invocation/local cells and read-only metadata. Compare old guest lookups/
   holders and current task state; distinguish terminal observations from
   future-allocation simulation. Preserve intentional effects for general bodies.
3. The retained single-task structural adapter now matches151/158 with actual
   child dispatch, push/shift/pop, holes, scalar captures and duplicate positions.
   Generic pop/splice/clear publication, resolved sparse restoration and actual
   successful ready-step release/dispatch and fresh text entry/push now preserve
   relative ownership. Actual ready dequeue, default callback body/finish and
   resumed cleanup now preserve full domain/layout/phase invariants across
   successful steps, driver prefixes and callback schedules. Finite default
   drain is now total from Ready with at most five outer steps per queued holder.
   Nine admitted guest commands now publish Ready, and finite dynamically
   admitted programs compose with total cleanup. The151 local/shift/leave/pop
   program derives its final oracle-compared state from an admitted initial heap.
   SV1 now checks an actual two-task shared-runtime execution, including shared
   saved-cell writes and last-releaser attribution. Focused cleanup now lifts
   over actual ambient peer-root occurrences and generic task count; its actual
   footprint recomposes protected ReadyPool and keeps the releasing task.
   Switching and guest publication now compose with this boundary, and finite
   admitted interleavings return quiescent ReadyPool. The ten-action SV1 witness
   derives its endpoint from one admitted initial heap. Next investigate153/159's
   sequential fidelity contracts before widening
   object-valued children/parent teardown and peer policies.153's
   negative retention and159's callback-visible outer lengths remain explicit
   open fidelity boundaries. A length-only staging adapter now derives physical
   markers at actual publication and samples actual callback entry, with total
   cleanup reusing the existing runtime and a sparse163 comparison. Raw
   quiescence does not commit completion metadata. Three-child159, held-owner161,
   arbitrary callback element access and153 retention remain separate gates.
4. Complete source aliases/providers, exceptions/cancellation and shared-heap
   callback continuation composition. Then discharge native storage, costs
   and parallel ownership/weak-upgrade/message-transfer protocols above.

Probes 151-152,156-158 and160 have elaborated model comparisons;153-155 and159 remain independent
oracle-only argument-unwind and graph controls. No claim of full
Perl fidelity, general graph reclamation, native thread safety or cheap spawn
follows from the current bounded executor.

## Async integration history (bounded kernel gate now checked)

Astra-high recommends a suspended finalizer whose completion requires a peer
task to run, before generalizing multi-object teardown. Current SV1 permits
switching only at guest-quiescent boundaries, so it does not establish this
central async behavior.

Use two retained views, one tracked object and one actual release-triggered
callback. The releasing task observes its local binding and readonly argument,
sends a request and suspends with its actual PC, queue and roots. The peer must
read its own binding, update an unrelated shared scalar and signal before the
callback can continue. Resume on the current shared heap: preserve the original
local/argument, observe the peer write, continue the saved instruction once and
retire the object through the existing dispatcher. Weak identity remains live
while suspended and expires on completion. The releasing task cannot advance
its next ordinary guest operation before the callback returns.

Split per-task invocation/cursor/argument-local/retirement/cleanup control from
the shared arena/frontier. Retain a target-owned automatic episode guard so
separate task control cannot dispatch that target twice. Count suspended roots
once and prove interleaved peer publication/resume preserves them, ticket/PC
association, task-relative views and current shared payloads. Initially restrict
peer operations to those that cannot cause another death. A second active
target, cancellation, resurrection races and arbitrary callbacks remain separate
gates. After the checked seam, use a std-only Rust two-worker experiment with
an actual request/reply rendezvous and no lock or borrow held over suspension.
Separate queue/handoff measurements from selector costs; neither lock-freedom
nor native throughput follows from this small experiment.

The one-target peer rendezvous and native two-worker gate now pass. Explicit
request and acknowledgment IDs distinguish successive waits at the same native
ticket/PC, with a stale-ack control after the new reply is ready. Astra accepted
both the proof and the three-test native experiment. Next generalize the actual
dispatcher to a bounded per-target identity/generation episode table: A remains
parked while the peer's actual last-owner release starts and completes B, then
answers A. Distinct capsule roots, task/target/ticket identity, readonly arguments
and weak expiry must be maintained on one current heap. Preserve the singleton
case as a projection. This table should also enable sequential three-child159
order/length coverage; do not implement it as two independent runtime heaps.

The bounded two-target overlap now executes, with full execution-specific
invariants at23 actual checkpoints and a discriminating late-child scheduler
regression. Next prove the NEW representation's admitted singleton step
correspondence (not merely the existing exact kernel adapter), then generic
command preservation/totality and native overlap. Keep graph/callback/source
provider, cancellation and weak-upgrade gates separate. The consolidated current
protocol and limitations are in ASYNC-FINALIZERS.

The singleton bridge now has generic counter/arena/plain-release, allocation,
registration and observe equations, plus the live-weak entry-label regression.
Next connect whole actual entry/drop and clear/finish. Terminal cursor versus
consumed task slot/recorded return requires an explicit relation. No native
widening or generic new-runtime command-preservation claim follows yet.

Both default finish outcomes and the complete finish opcode now commute with
the singleton projection, including failures and actual terminal metadata.
Next compose an actual admitted initial entry through registration/three ticks;
derive invocation identity and holder counts from entry/no-escape provenance.
Then lift generic new-runtime invariants and totality before native widening.

The finite initial public run now closes through the old dispatcher and all
three reference ticks, with a derived full framed callback boundary. Generic
pop decomposition/root-debt equations quantify arbitrary locations, selected
task, arena and unrelated roots. Next derive fresh argument zero→two→one→zero
from coherent arbitrary source ownership and generalize complete composition;
do not add more finite topology fixtures as a substitute for that lift.

Generic public entry now derives arena-independent fresh invocation identity,
two holders, one real payload owner and scalar coherence from original global
ownership. Next carry read-only/ticket facts through registration and observation,
derive clear's remaining holder, then derive total plain canonical retirement
from source inventory (including duplicates). Keep history freshness independent.

Original-source ownership now composes through uninterrupted registration,
observe and clear, deriving the remaining invocation holder, live observer,
scalar coherence and one actual/cached payload owner. Next total canonical
retirement with duplicate positions and peer/other-target retained holders.

Actual plain-drain totality and source canonical multiplicity/disjointness now
check, including duplicates and independent peer/other-target holders. Next
actual invocation release, then finalcount+canonicalocc+poppedocc=originalcount
for every cell and actual guest return. State stored weak-handle preservation
separately from its now-undef observation after target retirement.

Generic actual invocation release, total canonical drain and guest return now
check, including retained stored weak handles whose observations expire. Next
match final cached counts to actual roots, recover both-target Ownership, then
prove history/scheduler/other control preservation from valid source control.

Final actual roots now match final caches and recover complete both-target
Ownership from original source plus real execution. Next valid-control guest
closure: ticket/history/publication/scheduler and preserved parked/answered
argument payloads/readonly/request at entry, register, observe and clear. Close
this guest boundary before generalizing target/return-site or native overlap.

Guest-phase history/publication/scheduler and foreign readonly strong argument
association now check generically. Next intermediate whole Ownership plus
domain/guards/peer continuations, then source-composed full Valid at all five
actual phases. Do not infer arbitrary interleavings from uninterrupted helpers.

Intermediate whole Ownership now checks at every body prefix. Prefix control
requires no future drain witness. Next domain/guards/peer continuations, then
full Valid from the original source and actual executed prefix.

Peer continuations now check at every guest phase, retaining the foreign
answered request. Waiting-owner exclusion depends on TWO tasks. Next guards
and domain (including fresh-ID separation from both canonical lists), then
source-composed Valid. Larger pools require explicit independent rendezvous.

Complete guard/capsule preservation now checks at every phase. Next domain:
admitted current payloads, plain canonical children, observer/readonly bounds,
captured outer context and parent/child separation for both rows. Then compose
full Valid from the original source and actual prefixes.

Full source-composed Valid now checks for the entire uninterrupted default
first-target/guest-return path, including shared canonical children and expired
observer allocation. Next target/return-site generalization and actual async
operation preservation/totality, then native overlap. Existing phase helpers
must never restore old storage after a peer step.

Logical target symmetry now checks owner counters, whole referent dispatch,
control-tag renaming and complete Ownership without changing physical handles.
Next actual allocation/entry and remaining Valid symmetry, then transfer the
existing generic guest execution instead of duplicating its theorem stack.

Actual acquisition/allocation/entry/dispatch/drop symmetry now checks, together
with whole-state involution. Next public pop, callback execution/return and
remaining Valid symmetry, then transfer the existing guest execution theorem.

Public pop, registration, argument/canonical cleanup and complete guest/peer
return now commute, including failure and exact saved request matching. Next
whole finish/tick and remaining Valid symmetry, then full guest transfer.

Whole actual finish/tick symmetry now checks. Next full Valid symmetry, treating
active-row enumeration by multiplicity/permutation without reordering actual
dispatch/return history, then transfer the generic guest execution theorem.

Complete Valid symmetry now checks. Next expose an original-state either-target
trace of actual public pop, registration and three ticks with all phase states
Valid, transferring the existing first-target proof by involution.

The either-target original-state public execution now checks, including the
actual observed running PC-1 capsule/ticket/invocation capability. Next generic
CURRENT-state request, reply, idle-peer resume and PC-specific callback-step
Valid preservation, then peer-return composition and supported interleavings.
Only then widen native overlap; do not recompute old-entry snapshots on resume.

Current-state resumeAck full Valid preservation now checks; its public idle-peer
preflight is essential. Next complete requestPeer publication (waiting owner
and matching selected peer work), then reply with intentional plain scalar
replacement/alias visibility and unchanged holder/strong-owner counts. Follow
with current-state PC-specific ticks and peer-return/interleaving composition.

Actual requestPeer full Valid preservation and conditional totality now check.
Next reply: actual current-view cell, alias-visible replacement text, unchanged
holder/strong-owner counts and no write/ack publication on failed matching.
Then current PC-specific callback validity and interrupted-path composition.

Reply now has complete Valid preservation/conditional totality, actual-view
alias-visible text, unchanged holder/strong-owner counts and no write/ack on
failed matching. Next current callback steps with AT LEAST2 holders at PC1 and
both surviving invocation aliases and real scalar detachment at finish. Do not
reuse fresh uninterrupted count2->1 as an exact current-state assumption.

Current registration/observation full Valid and totality now check, including
actual observer/invocation identity and peer-child links. Current clear derives
its successful extra+2 to extra+1 count transition from actual roots. Next full
clear root/counter/domain closure, then current finish with surviving scalar
aliases versus actual last-holder detachment. Carry observer identity explicitly
for expiration/liveness conclusions; bounded raw IDs alone are insufficient.

Full current clear Valid and totality now check. Next PC2's three outcomes:
surviving scalar alias; final invocation detach with another strong payload
owner; complete canonical retirement. All must consume the current capsule once
and perform the actual guest/peer return. Carry actual observer identity.

PC2 admission/case splitting and shared consumed-prefix return/accounting now
check. Next derive complete Valid closure from the footprint and derived prefix
ownership, then derive both from each of the three actual finish storage paths.
Do not expose consumed-prefix state as a suspension boundary or infer foreign
argument survival from request matching alone.

Shared full finish closure now checks: canonical admission, foreign argument
protection, guards, domain, peer links, scheduler, publication and history.
Next derive its footprint and ownership premises from actual surviving-alias,
other-strong-payload and canonical-retirement finish paths, then compose async
steps and actual peer-pop entry. No consumed prefix may suspend.

The first public finish branch now checks end to end: surviving invocation alias
means real nonfinal release, one fewer holder, unchanged target owners/canonical
children, actual saved return and full Valid. Next prove actual last-holder
scalar detachment and target-owner decrement, splitting other-owner survival
from complete canonical retirement.

Actual last-invocation-holder detachment derives full internal Ownership and
suppresses redispatch through the actual guard. The rescued-target public path
now checks end to end, including expired scalar, live target and owner decrement.
Next use internal released ownership to derive total zero-owner canonical drain,
its exact root/counter delta, consumed footprint and full public finish closure.

All three actual current finish paths and generic running-callback totality now
check. The existing runner composes start/tick/request/reply/guardedresume safety
for arbitrary successful finite schedules and prefixes. Next actual needsPop
peerPop entry from original Valid: internal queue transfer, real root removal,
fresh child with saved peer authority and retained waiting owner. Separately
cover empty/hole/plain/nonfinal/suppressed no-child paths before adding peerPop
to the general fold. Then widen the native two-worker overlap experiment.

Real needsPop source/preparation/dequeue now check without post-pop admission.
Next derive same-waiting-target no-child from actual rooted ownership: aliased
invocation keeps holders, distinct final scalar leaves an independent payload.
Zero target owners cannot occur here. For different-target child entry, derive
inactive guard from original bidirectional guards and idle peer, then compose
fresh storage/readonly invocation/peer authority and full Valid publication.

Same-waiting-target public no-child execution and other-target inactivity now
check. Generic rooted erasure protects full capsule contracts. Actual aliased
scalar and hole peer pops derive Ownership/footprint and complete public Valid
through one optional-holder debt equation. Next final plain/weak scalar and
strong payload releases, keeping weak scalar removal separate from object-owner
decrement. Then actual distinct-target last-owner child entry and full peerPop
schedule admission, followed by native overlap and final framework review.

Final scalar surviving-target and plain/raw-weak pop paths now check with full
public Valid. Same-waiting-target pop is fully closed with no new dispatch.
Only distinct-target scalar1/targetowner1 child entry remains for admitted
nonempty-cell pop. Expose actual fresh ticket, readonly invocation, peer return
site and awaitingChild work together with the retained original owner/request;
then apply existing callback/return results and include peerPop in the fold.

Actual genuine child entry and full Ownership now check. Next preserve the old
strong readonly invocation through actual tombstone/append and recover complete
entry guards/domain/peer/scheduler validity. Fresh child ticket uniqueness must
follow from original bounded history and publication, not ticket freshness alone.
Then run the already proved current callbacks through peer return and include
peerPop in the interrupted schedule fold before native overlap/final review.

The complete current async finalizer/rendezvous kernel now composes generically:
actual peer-pop child entry/return and all successful public pop cases preserve
full Valid, and the existing supported schedule fold includes peerPop. Empty
view rejection is explicit. Next widen native two-worker evidence to overlapping
targets/current frontiers and adversarial handoffs, then reconcile the framework
coverage, cost contracts and remaining implementation assumptions for review.
Guest structural/parser/provider generality stays an explicit separate gate.
