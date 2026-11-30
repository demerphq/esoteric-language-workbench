# A finalizer that waits for another task

The checked rendezvous now lets a real last-owner callback suspend while a
peer task runs, reads its own localized binding, updates a shared scalar and
acknowledges. The callback resumes at its saved instruction with its original
local and readonly argument, sees the peer's update, and finishes through the
existing native release path. This removes the earlier experiment's restriction
that all switching occur after callback completion for this admitted slice.
Ordinary Perl supplies no async oracle; these are proposed execution policies.

## One shared heap and a runtime-free capsule

`TaskFinalizerCapsule.Shared` holds the one current arena, counters, native task
roots, target episode guard, dispatch frontier/history and readonly metadata.
`Control` holds code, PC, owner task, ticket identity, pause/done/registration,
invocation, arguments, saved argument locals and private-retirement metadata.
It contains no runtime or heap snapshot. Focusing reconstructs a temporary
native cursor against the current shared heap, selecting the callback owner.
Packing keeps the entire returned heap and its actual control.

Lean checks the owner-aligned round trip, current-heap/frontier use, selector
independence and exact native root inventory. Invocation, arguments and saved
argument locals each contribute their actual holder occurrences once. Ticket,
PC and observation history own nothing. Private-retirement metadata does not
add roots already supplied by the native task view. Structural context roots
remain separate; a generic multiplicity transport handles their list ordering.
This is logical storage decomposition, not a native memory-layout refinement.

Native `Aligned` applies to the owner-focused cursor. Scheduler selection may
name the peer while that capsule is parked. Peer operations never obtain the
suspended callback's argument array as their own argument environment.

## Request, publication, acknowledgment and resumption

`TaskFinalizerRendezvous` admits running, waiting, answered and finished modes.
Requesting consumes running mode, parks the single capsule and selects the
requested peer. The outstanding request records its identity, active target
ticket, owner, peer and saved instruction position. A reply requires that
selected peer and matching current ticket/owner/PC. It reads that peer's actual
context and publishes a write through its actual loaded cell before changing
to answered mode. Only answered mode permits one owner resumption.

The internal peer writer requires an occupied nonstrong old payload and actual
writability under the shared readonly metadata. It cannot cause a second death
or overwrite a readonly argument scalar. Generic laws preserve full framed
ownership, domain, native/ticket alignment, code/position and history through
that actual write. Access authority comes from the rendezvous's peer view;
the lower-level scalar writer alone is not a source-language access API.

Waiting blocks owner ticks, early resume and ordinary continuation return.
Answered mode rejects another reply; running mode rejects another resume.
Default native ticks preserve the full boundary and advance exactly once.
Only actual completed native return permits the owner continuation-return gate.
The target guard and consumed registration reject another automatic episode or
cursor start while parked. A state-threaded schedule is authoritative; arbitrary
reuse of historical mathematical states is not another live registration.

`Boundary` expresses full native callback validity over current roots. It does
not certify that every handwritten mode/request record has an actual producer.
The concrete construction supplies that provenance through actual entry and
successive request/reply/resume operations. No claim of general reachable-phase
adequacy for arbitrary client-created Pool records follows from Boundary alone.

## Actual checked construction

The witness starts from the existing admitted two-task heap. Actual local entry
creates `owner-local` and `peer-local` at the same source position in their
respective structural views, saving the original scalar in both frames. Actual
peer pop removes one holder of the child. The owner's actual pop then removes
the last holder, enters the real finalizer and creates its readonly argument.

The observe instruction executes at PC0. At PC1 the owner requests peer work.
The peer observes `peer-local`, changes the separately shared scalar from `b`
to `peer-update` and replies. The owner resumes at PC1 observing `owner-local`,
the unchanged argument and `peer-update`. Clear and finish then execute at PC1
and PC2. The target weak reference remains live while parked and after reply;
actual finalization retires it once, removes the argument cell and preserves
both active local views and the peer's shared update. The event trace contains
one request, reply, resume and each native instruction exactly once.

Every full boundary derives from the initial admitted heap and generic actual
publication/cleanup laws. The whole six-action schedule returns the actual
completed state. The owner continuation-return gate is closed until then.

## Limits and next evidence

One target and one capsule are admitted. Peer actions are plain writes with no
other death; two simultaneous finalizers, general callbacks, cancellation,
resurrection races, arbitrary providers, fairness and native atomic weak upgrade
remain open. The outer arrays remain explicitly admitted; their general object
association lifetime is unchanged. No throughput, lock-freedom or automatic
backend refinement follows. The native evidence below exercises this ownership/control trace on
two workers with real channels and no lock held over suspension.

Astra-high accepted this bounded seam. The original raw Lean `reply` consumes the
current waiting phase directly; the explicit transport layer below now accepts
and checks the externally supplied message ID. `guestReturn` is a gated runtime inspection, not a guest step.
The native evidence must test two requests at the same ticket/PC with a delayed
duplicate reply from the first arriving during the second. Use explicit request
identity matching or distinct reply channels; ticket/PC alone cannot distinguish
those messages. The two-request proof and native evidence below now discharge this
bounded transport obligation.

## Explicit transport identities and two native workers

`deliver` now matches the supplied request identity before performing the
current peer reply. `resumeFromAck` separately matches the answered request
identity before consuming owner resume. The authoritative Action language
carries both IDs. Raw reply/resume remain internal scheduler operations.
`TaskFinalizerTwoRequests` checks two waits with unchanged target ticket and PC:
request0 completes and resumes, request1 parks at that same PC, and a delayed
request0 message is rejected. After request1 is answered, acknowledgment0 still
fails while acknowledgment1 resumes. Full boundaries derive through the second
actual native completion; the referent is destroyed only once.

`formal/experiments/finalizer_rendezvous.rs` is an independent std-only Rust
experiment. Two real workers use channels and one shared mutex-protected heap.
The move-only capsule contains IDs and execution/argument control, no heap.
Incremental logical scalar/target counts, actual saved local holders, readonly
argument creation, release-triggered dispatch and final argument/canonical
release implement this bounded trace. An independent census verifies those
counts; it is never an operational lookup/release mechanism. Logical target
lifetime does not rely on host Arc backing-reference counts.

The owner begins on worker0 and resumes/finishes on worker1. The peer also runs
on both workers. Each worker processes an unrelated idle probe after parking
its task; it is not blocked waiting for that task's peer. No mutex guard or
borrow spans a channel send/receive. Actual task-local views and argument roots
survive both transfers. After callback return both actual saved local bindings
restore, preserving the peer's shared update.

Three tests check the complete worker trace, guarded readonly/strong-scalar and
out-of-range-peer rejection, and the discriminating stale acknowledgment case.
A delayed acknowledgment is rejected both while request1 is waiting and after
its valid reply has installed Answered(request1). The latter would incorrectly
succeed if resume accepted any answered phase at the same target ticket/PC.
A temporary mutation making precisely that change fails the focused test;
`evidence/native-finalizer-rendezvous-mutant.txt` records the expected failure.
The source mutation is not part of the runtime or proof.

Reproduce without Cargo or additional dependencies:

```sh
rustfmt --edition 2024 --check formal/experiments/finalizer_rendezvous.rs
rustc --edition=2024 -O -D warnings --test \
  formal/experiments/finalizer_rendezvous.rs -o /tmp/ruperl-finalizer-rendezvous-tests
/tmp/ruperl-finalizer-rendezvous-tests
rustc --edition=2024 -O -D warnings \
  formal/experiments/finalizer_rendezvous.rs -o /tmp/ruperl-finalizer-rendezvous
/tmp/ruperl-finalizer-rendezvous
```

`evidence/native-finalizer-rendezvous.txt` records the source digest, compiler,
actual test output and one run. Its single sample reports first handoff,
peer round trip and completion separately. These include queue scheduling,
validation and VM work, so they are not selector costs, throughput measurements
or a claim of constant-time complete finalization. The mutex serializes these
short publications; there is no lock-free or general weak-upgrade claim.
A ten-second receive timeout detects a stalled test; channel causality, not
elapsed time or sleeps, determines the experiment's execution order.

Astra-high independently ran all three tests, verified the evidence digest and
accepted the checkpoint. Next replace the singleton target guard with a bounded
per-target identity/generation table: keep A parked while the peer's last
release enters and finishes B, then answer A. Distinct roots, tickets, weak
lifetimes and task locals must survive that overlap on the same heap. The
singleton behavior must remain a projection, rather than another copied heap.

## Shared keyed referent-release decision

`ReferentDispatch` now factors the actual outgoing referent owner decrement
from callback allocation/control. A full strong handle resolves to an admitted
target key, whose maintained radix counter is decremented. Nonfinal release
keeps execution; a last release consults only that target's guard and requests
either suppression or a new episode. Unknown handles fail. No payload copy,
argument holder or additional logical owner is introduced by this kernel.
Generic laws establish the exact target counter delta and independence from
all other targets' guards.

`ReferentDispatchSingleton` instantiates that decision with the original Unit
counter key and actual existing beginEpisode. Its dispatcher and scalar-drop
adapter equal the existing actual native functions for every input, including
missing/invalid failures, suppression and real entry. Actual HolderDetach stays
the shared scalar release kernel. The established one-target implementation
and its proof stack remain the behavioral reference. This exact adapter result
is not yet the later two-target-table projection or an overlap theorem.

Next put that decision behind the shared two-target arena. Public rejection
when the selected task is already occupied must preserve the scalar/payload
and counters, or retain an explicit release debt; no partial lost destructor.
While A waits, B's actual finalizer must return to the interrupted peer action,
which then replies to A. A's own row/control/roots/weak liveness/request must
survive B even though the shared allocation/ticket frontier and history advance.

## Shared two-target entry and atomic failure boundary

`MultiTargetFinalization` now holds one scalar arena/holder table, a keyed target
owner table, two object rows and two task records. Object rows carry canonical
children, liveness and their own active guard. Task capsules contain control,
target and return-site metadata, never a second heap. Shared ticket/frontier
history and readonly metadata remain singular. Generation-correct resolution
selects the actual target row; a different generation at the same index fails.

Actual HolderDetach and keyed referent release lead to fresh argument entry.
`EntryFootprint` proves one arena append, two holders for that fresh scalar and
one strong payload owner for the resolved object. Unrelated object rows and
complete other tasks stay unchanged. The selected task's binding, current
structural context and pending peer work also stay unchanged, and the new
capsule stores exactly the supplied return site. Global ticket history advances;
those facts do not incorrectly freeze the whole shared state while A waits.

The busy-task control follows actual final-holder detachment, actual loaded
strong payload and last target-owner decrement through a refused second entry.
The pure prepared operation returns None; committing that failure projection
keeps its entire immediate input. This is not an imperative rollback theorem:
native mutation must preflight or publish atomically, and the failure remains
visible to the caller. The projection helper is not a guest success API.

Astra-high accepted the entry boundary. The caller still must cover the WHOLE
peer operation atomically: if it prepares a view pop and advances pending peer
work before a failed entry, it must preserve the original pre-pop state. A
supplied `.peer request` return site also needs provenance from A's actual
matching outstanding request and stage. Low-level beginEpisode and the entry
footprint alone do not prove that source history. Full global ownership and
guard/capsule bijection, callback execution, B's return into its interrupted
peer action, the overlapping trace and the new representation's singleton
projection remain obligations. No completed two-target runtime is claimed.

## Whole peer-pop publication and return-site provenance

The peer pop now checks A's actual stored waiting request/guard and the selected
peer's actual needsPop record. It refuses an already busy peer before preparing
any view change. Actual removeLast moves the removed holder into the existing
context release queue; generic laws preserve the global holder inventory,
including holes and repeated IDs. Cells, counters and object rows stay unchanged
during that preparation, and A's entire task stays unchanged.

The public pop consumes the actual queued holder through the shared detach and
keyed dispatcher. A failure there returns None for the WHOLE operation; its
failure projection keeps the exact original view and pending peer record, not
only the intermediate popped context. This remains immutable publication, with
an explicit unsupported result rather than a guest rollback implementation.

If the operation installs a child callback, generic dispatch/drop framing and
the actual preparation establish its `.peer request` return site as the original
matched request. This closes the caller boundary identified in entry review.
Astra-high accepted the whole peer-pop/root/provenance checkpoint. Next child
finish must consume that return continuation and advance awaitingChild to
afterPop once, leaving A parked until actual peer write/reply. Full new global
ownership/bijection, callback execution, overlap and singleton projection remain.

## Actual child callback and return to peer work

The two-target callback adapter now consumes registration and executes the
fixed observe/clear/finish tape against the current task slot and target row.
Ticket, owner, readonly invocation payload and admitted code are checked.
Clearing actual argument holders preserves independent invocation ownership.
Finish releases that invocation while its target guard is still active, then
uses the stored owner count to choose canonical retirement or survival.

Public finish retrieves the actual current capsule; its saved `.peer request`
site drives the caller handoff. The exact current awaitingChild work must match
A's stored waiting request. Success advances it to afterPop, leaves A's actual
request parked and consumes the child task's callback slot. The handoff cannot
consume awaitingChild again, and repeating public finish/tick/start fails.
Generic laws connect the public finish to its actual capsule and return helper,
without assuming a chosen endpoint. Astra-high accepted this protocol seam.

This is not yet a full ownership-preservation or termination theorem for the
new runtime. Rescue currently consults the maintained count; the global
invariant must connect it to real surviving owners. Plain retirement rejects
a detached strong payload, but a nonfinal shared holder can pass without loading
its payload. A separate domain invariant must therefore require admitted plain
canonical children. Generic protection of all original A payloads/control
through B cleanup, the full overlap trace and singleton projection remain due.
Next compose actual peer write/reply and identity-checked owner resume.

## Actual overlap, complete execution certificates and scheduler handoff

The two-target runtime now executes the actual 22-action overlap: A waits while
B enters and finishes, the peer writes/replies, A resumes on the current heap,
then both local frames restore. All 23 checkpoints have execution-specific
certificates for exact global ownership, generation/ticket/capsule association,
plain canonical children, bidirectional peer links, selected runnable callback
and unique episodes. B's weak binding and actual argument observer expire before
A's; both durable observers remain nonowning after their capsules return.

An authentic alternate path also checks the scheduler refusal: after replying,
the peer restores/pops saved B and starts its callback. A cannot steal selection;
B finishes first and A can then resume. The internal identity-only bypass
reproduces the bug, so the regression discriminates the public idle-peer guard.
These are bounded executions and generic protocol/footprint laws, not universal
preservation or termination for every new-runtime command. Next prove the new
representation's singleton step correspondence before native two-target work.
See ASYNC-FINALIZERS for the current consolidated boundary; older milestones
below record the order in which earlier restrictions were discharged.

`MultiTargetProgram` threads actual successful operations through one state;
the example snapshots are checked against Some results, so fallback definitions
do not admit failed steps. The ledger proves holder exactness for every natural
scalar ID, scalar occupancy/coherence, and target-owner equality from actual
occupied strong scalar payloads. Multiple scalar aliases count as holders but
do not multiply payload owners. Canonical contents are independently required
to be plain, including nonfinal shared cells that releasePlainMany does not load.

The main witness checks A's whole task and row through B's cleanup while global
ticket history advances to [0,1]. B returns first; completed episode order need
not equal invocation order. Resume preserves current shared storage, owner
counts, rows and frontier, rather than restoring a suspended heap. Both actual
local restorations retain the peer's shared scalar update.

Public resumeAck checks full request identity and selected idle peer. The raw
resumeMatched helper is internal to that guard and the discriminating regression;
it is not an admitted Action. The bounded scheduler permits parked callbacks
off-selector, but requires a starting/running callback to own selection. This
is a policy for this slice, not a general preemptive scheduler or fairness proof.

Before expanding the Rust experiment, relate this representation's admitted
singleton steps to the old reference: actual arena and holder counts, pointwise
target owners, weak/readonly argument state, control/tickets, events and failures.
Keep the default/no-private/plain observed-head restriction explicit. This is
separate from the already exact ReferentDispatchSingleton adapter. Generic
new-runtime preservation and totality remain necessary after the representation
bridge; endpoint certificates for 23 states cannot replace them.

## Singleton representation bridge: first checked operations

`MultiTargetSingleton` projects the actual first-target radix subtree, preserving
lookup, acquisition and the complete release result, including underflow. It
maps the one actual scalar arena/holder table and current event stream directly.
Outer contexts become proof-only captured scalar holdings in the reference
runtime. Their multiplicity is retained; this does not equate guest capture-slot
APIs or turn outer-object frames into native child-object ownership.

Generic equations now compare scalar detachment and plain canonical retirement,
including unsupported failures, actual strong argument allocation including a
dead-target refusal, callback registration and the observe instruction. Observe
compares failure when the actual argument is absent as well as success. The
projection retains the task's durable nonowning observer after capsule return.
The intended full singleton relation additionally excludes the second object,
other capsules and private retirement, and focuses the selected owner.

This work exposed an entry-event discrepancy: generic weak-value display in the
new runtime reported a live weak object, while the old fixed-tape entry records
only a text label and otherwise undef. Entry now uses that same text-only rule.
A generic observation equation covers every canonical payload, and an actual
last-owner live-weak-head regression distinguishes this from the former rule.
Its second target is absent. This is model-to-model evidence, not a new claim
about Perl's arbitrary destructor output.

The bridge is partial: whole callback entry/drop, default clear and finish step
correspondence still need proofs. Finish must relate a terminal old cursor to
the consumed new capsule and recorded return, preserving the actual observer.
Do not infer generic new-runtime ownership preservation or full backend
refinement from these component equations.

Whole first-target entry, referent dispatch and scalar drop now commute with the
complete projected Option Runtime, including active/dead entry refusal, holder
underflow, missing final payload, nonfinal aliases and own-active suppression.
The actual detached scalar supplies its strong handle. No chosen endpoint or
per-target heap copy is a premise. Dispatch/drop require the selected callback
slot to be empty whenever the first guard is absent; this is stronger than only
requiring it at a last-owner entry, but sufficient for the singleton fragment.
Astra-high accepted these equations. Default clear and finish remain next;
finish needs actual guest-return provenance, no peer work/private retirement or
argument locals, and both retirement and surviving-owner cases.

The actual default clear opcode now commutes with the reference cursor tick.
Its admitted single argument has two holders; clearing @_ removes one while
the invocation stays independent. Actual entry establishes that this argument
is the invocation cell; that identity must be carried when composing the whole
callback. The component clear equation alone does not establish it. Astra-high
accepted the default-step scope. Arbitrary mutated argument arrays are outside
this bridge. Next finish must compare the post-invocation target-owner count
and relate the old terminal cursor to the actual guest return and consumed slot.

## Both terminal outcomes and the complete finish opcode

The singleton bridge now compares retirement and surviving ownership after
releasing the actual invocation scalar. Both results include the complete
projected runtime, actual return list, empty-capsule flag and durable observer.
The whole finish opcode relates the old terminal cursor to the consumed new
slot through a proof-only cursor shell. The return record is read from the new
state and must append exactly the actual target/ticket/task tuple once.

The retirement equation includes missing canonical storage and actual plain-child
release failure. A generic frame law proves that this cleanup changes only
cells and holder counts; registry retirement can commute across plain cleanup
because that helper does not inspect liveness. No restored snapshot or hidden
owner census supplies the result. The surviving case retains canonical storage
and object liveness after decrementing the maintained owner count.

The fragment requires actual guest return, no peer work/private retirement or
argument-local frames, a registered unpaused associated first-target callback
at PC2, empty arguments and one invocation-scalar holder. The target count is
positive; its post-release value distinguishes retirement from survival. This
covers other surviving strong payload owners. An escaped alias retaining the
invocation scalar itself has holder count greater than one and remains outside
this bridge. Scalar-holder multiplicity and target-owner multiplicity must not
be conflated.

Next compose entry, registration and the three default instructions from one
admitted initial heap. Derive the argument/invocation identity and two-to-one
holder transition from entry/no-escape provenance, rather than assuming them
at each endpoint. These per-step equations do not yet prove arbitrary new-runtime
program invariants, general callback termination or native parallel refinement.

## Initial public execution and the release-debt bridge

A ten-action source execution now begins with two identical outer views over
one scalar holding the first target. The peer's public pop releases a nonfinal
alias without a destructor. The owner then localizes a binding, pops the last
strong scalar, registers the callback, runs observe/clear/finish and restores
the local. The actual fresh argument is also the invocation cell; its maintained
holder counts are derived as 2 at entry, 2 after observation, 1 after clear and
0 after finish. The execution records one destruction event and one actual guest
return, consumes the capsule and leaves the stored argument observer expired.

The integration covers three payload configurations on this fixed topology:
distinct texts, empty texts and equal texts. It does not quantify arbitrary
text values, cell identities or layouts. Generic per-step equations remain
independent of those concrete text configurations. Direct normalization of
symbolic whole-state executions was prohibitively expensive, so the integration
keeps this finite scope explicit instead of increasing proof limits indefinitely.

The projected actual started cursor has full framed ownership, domain,
alignment and history proved from the generated heap, with retained=[] because
both outer contexts are already in projected task holdings. Each actual new
instruction is related to its actual old cursor tick by the generic step
equations. The existing generic three-tick theorem supplies a terminal witness;
determinism identifies it with the projection of the actual new finish. No
intermediate endpoint-validity premise supplies the completed result.

The old entry also follows the actual dispatcher. `MultiTargetSingletonPop`
decomposes public final-position removal into its real transient release-debt
input, then applies scalar-drop correspondence. This generic equation covers
arbitrary cell IDs, selected task, arena size/frontier and unrelated holdings.
Its root-delta law preserves saved frames, duplicates, peer and canonical roots:
source inventory equals the remaining inventory plus the one removed occurrence.
The maintained cache still includes exactly that outgoing debt until dropCell
consumes it. This prefix is not independently called balanced or quiescent.
The finite source execution instantiates this bridge before old registration.

Next derive fresh-argument counts and continuation phase facts from coherent
arbitrary source states, then generalize the complete callback composition.
The finite integration is not generic preservation of the two-target runtime or
its arbitrary programs, and it does not yet authorize native parallel refinement.

## Entry from coherent arbitrary source ownership

`MultiTargetSingletonEntryOwnership` now removes the fixed-location and arena
assumptions for actual public entry. It starts with the original heap's global
ownership predicate, actual supported final-position removal and a loaded
strong first-target scalar. Its two last-release premises are distinct: the
scalar has exactly one root occurrence, and its payload is the target's only
actual strong scalar owner. The target guard is inactive; the public availability
check supplies the selected idle task.

Source coherence proves the append index has zero holders because lookup at
that index fails. The outgoing occupied scalar lies inside the old arena and
is therefore different from the append index. Actual tombstoning preserves
arena length and coherence. Actual owner decrement then enters the callback;
no post-entry count or validity certificate is assumed. The result derives
arena growth by one, two fresh scalar holders, one actual strong payload and
maintained target owner, full scalar coherence and the exact stored entry
capsule/ticket. The general entry footprint frames unrelated rows, tasks,
contexts and the shared frontier.

This establishes entry, not successful retirement or a complete runtime
invariant. Registration/observation must carry the actual ticket and read-only
argument; clear must derive one remaining holder from these effects. Total
retirement still needs admitted plain canonical children with available holder
multiplicities derived from original ownership, including duplicate positions.
Fresh ticket history is an independent control condition and does not follow
from scalar/object ownership alone. Astra-high accepted the coherent-source
entry theorem and these limits.

The arbitrary-source construction now continues through actual registration,
observation and clear. Read-only status and the actual target ticket/association
come from the real entry. Registration and observation retain the derived two
holders; actual clear establishes one remaining invocation holder. Full scalar
coherence survives, the argument observer resolves, and both the maintained
target count and actual strong-payload count remain one. The public-source
composition assumes no intermediate count or validity certificate.

These are uninterrupted default-body equations. Their proof descriptions of
successive states do not store an old heap in a runtime capsule or authorize
resuming against a snapshot after peer execution. Generic async interleaving
preservation remains distinct. Fresh ticket history also remains independent.
Next total canonical retirement must count every list occurrence, retain any
peer/other-target holders, and preserve their actual payloads after the invocation
is removed. Distinct child IDs are not an admissibility requirement.

`MultiTargetPlainRetirement` now makes the actual plain drain total from scalar
coherence, sufficient cached holdings for every occurrence and actual plain
payloads. The exact reference-helper equation transfers its existing scalar
proofs without requiring the whole singleton native domain: unrelated strong
cells may belong to other targets. The result gives the precise holder delta,
full scalar coherence, unchanged strong-payload counts for every handle, frozen
nonstorage state and preservation of each stored payload with a remaining holder.

`MultiTargetCanonicalSource` derives enough holdings from the original global
root inventory. Actual plain children are inside the old arena and distinct
from the outgoing strong scalar and fresh append index. Their cached holdings
survive actual entry/body unchanged, including duplicate positions and aliases
held by peers or another canonical list. Astra-high accepted these helper and
source equations. The remaining composition is final invocation removal, the
complete original-to-final holder equation and actual guest return.

Stored-payload preservation does not promise unchanged weak observations. A
retained weak scalar can keep the same weak handle while the retiring target's
registry makes its visible value undef. The composed finish must state that
stored-versus-observed distinction explicitly.

## Actual invocation release, canonical drain and guest return

The arbitrary original-source proof now completes actual public pop,
registration, observe, clear and finish through the real guest return. It
requires the source ownership predicate, actual supported removal/loaded strong
scalar, separate final-holder/final-owner facts, an inactive target guard and
actual plain canonical children. No endpoint validity or post-entry count is
an admission premise. Unrelated roots and duplicate canonical IDs are allowed.

For every scalar the final cached count plus its canonical-list occurrences
plus the original popped occurrence equals its original cached count. The two
invocation acquisitions and two releases cancel. Actual invocation removal
leaves a coherent tombstone, canonical cleanup is total from original support,
and the saved guest continuation records the real ticket and consumes the slot.
Terminal metadata gives an expired nonowning argument observer, dead target row,
zero cached and actual target owners, no retained callback and no extra cleanup
event. Every independently retained original scalar keeps its stored payload.

A retained weak scalar remains occupied with its stored weak handle, while a
read after the target row retires yields undef. This is explicitly distinct
from preserving its visible value. No eager scan of buried weak references is
needed for this registry observation contract.

Astra-high accepted the generic execution and terminal facts. Next match the
original-to-final cached-count equation to the ACTUAL final root inventory and
recover the complete ownership predicate for both targets. Control-history and
scheduler preservation must start from a valid control state; storage ownership
alone does not establish freshness or runnable selection. Generic async
interleavings and arbitrary guest callback code remain separate gates.

## Whole final ownership for both targets

The actual final root inventory now matches the all-cell cached-count equation.
Canonical removal and the real popped position account for exactly the roots
that disappear; every other task holding and the second target's entire row
are framed. The only lost strong payload is the original reference to the
retiring target. These results recover the complete `Ownership` predicate:
all scalar counts/coherence, both target counters, both live flags and both
canonical-presence flags.

The public theorem obtains actual pop/start/observe/clear/finish witnesses from
original source assumptions and returns actual final both-target ownership.
It does not accept a final ownership certificate as a premise. Retained cells
may be shared with a peer or another canonical list, and duplicate child IDs
remain supported. Astra-high accepted the storage closure.

`MultiTargetGuestControl` now recovers ticket history, publication and scheduler
preservation from initially Valid control at entry, registration, observation,
clear and return. The frontier advances once; the fresh episode belongs to the
active row until completion moves it into returned history exactly once.
Completion order remains independent of dispatch order. Request frontier and
previous readonly entries remain unchanged.

The entire other task and second-target row are framed. More strongly, an
unrelated capsule's actual strong invocation scalar survives every phase,
including real canonical cleanup, and stays readonly. Its current-heap capsule
association and request-alignment predicate remain valid; preserving only its
ticket identity would not establish this. These are generic phase theorems
over the actual entry and drain, whose existence the original-source execution
theorem already derives. They are not a theorem for arbitrary intervening peer
operations or arbitrary guest callback code.

`MultiTargetGuestOwnership` now establishes whole ownership at entry,
registration, observation and clear directly from original source ownership.
The actual popped holder and the two fresh invocation holders have separate
root/count deltas. Registration and observation retain owning roots; clear
removes exactly the argument-list holder. Replacing the outgoing strong scalar
with the fresh invocation preserves every handle's payload-owner total.

Body control guarantees now require no successful future cleanup: the drain
hypothesis applies only to the returned phase. A scheduler can use prefix
ownership and control facts without assuming eventual completion. This does
not itself prove preservation under arbitrary intervening peer operations.

`MultiTargetGuestPeers` now preserves full peer continuations at every phase.
In this TWO-task model, a foreign waiting owner would require matching work on
the guest-selected task, contradicting guest availability. No outstanding peer
work is therefore possible at this source. A foreign answered owner remains
possible: its actual acknowledgment and capsule stay pending throughout this
guest execution. The result preserves them rather than silently dropping the
request or authorizing an early scheduler handoff. A larger pool may have an
independent guest alongside another pair's rendezvous; the exclusion does not
generalize to that case. Astra-high accepted this bounded distinction.

`MultiTargetGuestGuards` now preserves the complete guard/capsule invariant
at all five phases. Every active row still names its actual task capsule, and
every actual capsule keeps its current strong readonly invocation association,
observer bounds, argument shape and mode-specific request contract. Entry and
body checks use only their executed prefixes. Finishing consumes the selected
capsule/guard while framing the other row and task. A constructive Nat equality
instance keeps the combined membership proof within the existing axiom budget.

`MultiTargetGuestDomain` now closes the complete domain. Both original canonical
lists lie below the fresh invocation ID, even when they share children. Actual
body payloads are original or the fresh invocation; completed storage is an
actual subheap of the original arena. A child retained by the second canonical
row stays occupied with its original plain payload after first-row retirement.
Parent-root multiplicity cannot increase except at the fresh invocation, which
preserves the role separation independently of any runtime root census.
Readonly flags, captured outer contexts and observer allocation bounds survive.
An expired nonowning argument observer remains allocated metadata; it need not
resolve to an occupied scalar.

`MultiTargetGuestValidity` composes ALL fields of `Valid` at entry,
registration, observation, clear and return. Its public-source theorem obtains
successful actual pop/start/observe/clear/finish and real cleanup from original
Valid control, guest availability, actual supported final removal, separately
last scalar-holder and last strong-payload-owner facts, inactive first guard and
the original canonical list. Plain children follow from the source domain.
Neither endpoint validity nor successful future cleanup is an admission premise.
The standalone body-phase theorem requires no future drain witness.

This closes the generic uninterrupted FIRST-target/GUEST-return default path.
It does not prove arbitrary interleavings, arbitrary callback code or general
thread-pool scheduling. Next generalize the target and return-site seam, then
prove preservation for actual async operations before widening native overlap.

## Target symmetry of the shared storage and dispatch kernel

`MultiTargetSymmetry` exchanges logical first/second names while preserving
physical handles, scalar payloads, invocation control, task IDs and frontiers.
Only owner-table root subtrees are exchanged; the scalar-holder table and arena
remain shared. Actual owner lookup/mutation/release and the entire keyed
referent-dispatch Option result commute with this renaming, including missing
handles, underflow, nonfinal release, suppression and episode-entry decisions.

The proof-level state renaming updates row names and target tags in capsules,
requests, peer work and return records. Exact task roots and every global root
multiplicity remain equal, although canonical enumeration order reverses.
Complete storage ownership, weak observations and readonly status are preserved.
Next carry this symmetry through actual allocation/entry and the remaining
Valid fields before transferring the full public guest theorem to either target.
Kernel symmetry alone is not yet that complete execution transfer.

`MultiTargetSymmetryEntry` now proves whole configuration/state involution and
exact Option correspondence for actual value acquisition, scalar allocation,
episode entry, dispatch and scalar drop, including failures. Entry compares the
entire published state, including the physical destruction event and event order.
Both targets and both return-site forms are arbitrary at this seam. Peer-request
tags change while their physical handle, ticket, task and position stay fixed.
Next public pop, callback execution/return and complete Valid symmetry before
transferring the existing first-target guest execution theorem.

`MultiTargetSymmetryCallback` now covers actual public guest pop, registration,
argument-list cleanup, canonical cleanup and complete callback return, including
all failed Options. Actual waiting-request matching is invariant: logical
renaming does not weaken the physical handle/ticket/task/position checks.
Peer return still requires the exact request and awaitingChild stage before
advancing to afterPop. Return append changes only the target tag and retains
ticket, task and order. Next whole finish/tick and remaining Valid symmetry.

`MultiTargetSymmetryFinish` now compares the entire actual finish and tick
Options on arbitrary inputs, including unsupported failures. Surviving owners
retain liveness; zero-owner retirement runs actual canonical cleanup and then
the actual saved guest/peer return. Observation loads the actual argument and
clear rereads the actual resulting callback slot before advancing its PC.
The proof-only retirement branch is identified with the existing finish
expression; it adds no alternative runtime behavior. Astra-high accepted.
Next complete Valid symmetry, accounting for reordered active-row inventory
without reordering chronological dispatch or return history.

`MultiTargetSymmetryValidity` now preserves ALL seven Valid fields. Guard,
capsule, peer and scheduler predicates agree under renaming; current payloads,
captured contexts, observer bounds and parent/child separation remain admitted.
The active-ticket inventory is a permutation, so uniqueness, length and
membership survive without equating its row-enumeration order. Dispatched
history remains unchanged and returned records retain chronology. Next expose
the actual complete default guest trace for either target in the original state,
using involution and these operation/invariant equations for the second case.

`MultiTargetDefaultGuest` now states the public result for EITHER target in the
original unswapped state: successful actual pop, registration and three ticks,
with complete Valid at all five actual boundary states. The second-target case
transfers the first-target proof by exact operation correspondence and whole
state/config involution. Neither an endpoint certificate nor future helper
success is an admission premise.

The observed state additionally exposes its real running PC-1 capsule for the
released target, original ticket and invocation cell, actual argument list,
registered/unpaused flags, selected task and current-heap association. This is
the starting capability for requestPeer. Peer availability stays separate:
another valid task can still hold an answered capsule. Next prove real async
request/reply/guarded-resume and callback steps preserve Valid directly from the
CURRENT state, then compose the peer-return path before widening native overlap.

## Current-state acknowledgment preservation

`MultiTargetControlFrame` proves that actual request and guarded resume keep
the current shared storage, exact owning-root inventory, contexts, observers,
readonly IDs, ticket frontier and chronological episode records. Its generic
frame theorem preserves ownership, domain, publication and history; it does
not claim that those storage facts alone authorize control or scheduler changes.

`MultiTargetResume` now proves complete Valid preservation for actual successful
resumeAck from a valid CURRENT state, with no entry snapshot or saved heap input.
The public preflight requires the selected peer to be idle. The exact answered
owner capsule is authorized by its current row and request, becomes running
without losing its PC/argument and receives selection. Actual current storage
and frontier survive. The raw internal identity-only resume is not covered;
the earlier scheduler regression demonstrates why its preflight matters.

Astra-high accepted. Next prove both sides of actual requestPeer publication
(waiting owner plus matching selected peer work), then actual reply including
its intentional shared scalar write. Reply may replace plain text, undef or weak
payloads; scalar holders and strong-owner counts stay, while aliases observe
the new text. It must not inherit resume's unchanged-payload guarantee.

`MultiTargetRequest` now proves full Valid preservation for actual successful
requestPeer from a valid current state. One publication parks the owner at PC1
and installs the same full request in selected peer work at needsPop. The
request counter advances once; finalizer ticket frontier, heap and argument
holders stay. Actual request matching/alignment and both guard directions check.
The observed continuation plus a distinct idle peer with no pending work also
derives a successful valid request; neither an endpoint certificate nor future
cleanup is assumed. Astra-high accepted.

Next actual reply, exposing the scalar resolved through the peer's current
view and alias-visible replacement text. Failed matching must publish neither
the write nor acknowledgment; holder and strong-owner accounting must survive
the intentional plain payload change. Then current callback steps/composition.

`MultiTargetPlainWrite` now proves the actual plain-to-text replacement keeps
complete Valid, scalar occupancy and every handle's strong-owner count. Identity
aliases see the new text; unrelated cells keep their stored payloads. Protected
strong invocation scalars cannot be the loaded plain cell. Canonical/plain
admission and observer allocation survive the actual same-length arena update.

`MultiTargetReply` composes that actual forward write with acknowledgment control
on the UPDATED heap and proves full current-state Valid for successful reply.
It identifies the cell resolved through the peer's current view and proves every
task view resolving that scalar sees the replacement text. Holder/owner tables,
ticket/request frontiers, dispatch/return chronology and events stay unchanged.
Failed request matching yields the whole None result and exact immutable input
projection, publishing neither write nor acknowledgment. A valid matched afterPop
peer with a loaded writable plain cell also has a successful valid reply.

Astra-high accepted. Next current-state callback steps must allow additional
aliases: PC1 provides AT LEAST two scalar holders through invocation and @_;
clear consumes only the argument-list holder. Finish must cover both actual
last-holder detachment and a surviving scalar alias keeping its strong payload
and target alive. Fresh uninterrupted counts are not valid current-state inputs.

`MultiTargetControlStep` factors current control progress from storage ownership
and nonowning observation. A starting/running capsule advancing while keeping
target and return site preserves actual request matching and whole peer links,
including an awaitingChild continuation. Root equality plus an allocated new
observer supplies the storage/domain/accounting part independently of control
authorization and scheduler selection.

`MultiTargetCurrentBody` now proves actual registration and PC0 observation
preservation AND totality from the current Valid state for either target and
return site. Actual observation identifies its loaded argument with invocation
and records that scalar ID in the task observer. Raw Valid only bounds observer
IDs; later expiration/liveness claims must carry this actual identity explicitly.
Any current valid running PC1 capsule can also issue a valid request to a
distinct idle peer, even after shared frontier/storage changes.

`MultiTargetCurrentClear` derives the actual PC1 invocation/argument shape and
AT LEAST two cached holders from original current roots. Extra aliases supply
extra: the real clear opcode leaves extra+1 holders and the strong scalar
occupied, without changing the task observer ID. No exact2 or successful-clear
premise is assumed in the public-source wrapper. Next match its root/counter
deltas for full clear Valid, then prove both PC2 alias-survival/detach branches.

Current PC1 clear now preserves complete Valid and is total from the original
current Valid state for either target/return site, with arbitrary additional
scalar aliases. The all-cell actual-root delta and actual nonfinal counter
decrement agree on one removed argument occurrence. Scalar occupancy and both
target owners remain exact; the smaller parent inventory keeps role separation.
The invocation scalar stays occupied with extra+1 holders. Actual observer
liveness follows only with the PC0-established observer/invocation identity,
which clear explicitly preserves. Astra-high accepted.

Next PC2 must expose three outcomes: another scalar holder keeps invocation
and target alive; final invocation detachment with another strong payload keeps
only the target alive; absence of both runs canonical cleanup and retires the
target. Each consumes its current capsule once and returns to its actual guest
or matching peer continuation. Scalar-holder counts and payload owners remain
different quantities throughout these cases.

`MultiTargetFinishSource` now derives PC2 readiness and three exhaustive
ownership cases from the CURRENT valid running capsule. The invocation root
supplies at least one scalar holder; its actual strong payload supplies at least
one target owner. No observer identity or fresh uninterrupted counts are assumed.

`MultiTargetFinishPrefix` defines an internal consumed-prefix footprint for
invocation/canonical cleanup. It preserves foreign tasks/rows, current context,
readonly IDs, selection and frontiers, while allowing only payload removal,
canonical removal and consumption of the finishing capsule/guard. This prefix
is NOT a suspension boundary: its removed guard still owes one return ticket.
The actual return restores the original episode inventory up to permutation,
without changing dispatch/return chronology.

Saved return authority is extracted before removing the actual capsule. Guest
return requires the actual empty work slot. Peer return requires the same
awaitingChild request, a distinct waiting owner and a distinct guarded target.
The footprint preserves that match. Actual completeReturn is then total and
advances only this work to afterPop on CURRENT storage. Derived prefix ownership
protects every foreign invocation through its real roots; subheap preservation
identifies its original strong payload and readonly scalar. Request matching
alone would not supply that storage fact. Return preserves all owning roots and
storage, hence derived prefix ownership. Astra-high reviewed the design.

These are reusable finish seams, not yet a public finish theorem. The three
actual storage branches must still derive the footprint and ownership; complete
Valid closure and interrupted execution composition remain next. Internal raw
completeReturn is not a replay-protected public operation.

`MultiTargetFinishClosure` now recovers all seven Valid fields at the actual
return, conditional only on a storage branch deriving Consumed and current
Ownership from the original valid ready source. Canonical membership shrinkage
alone does not establish plain payload survival: current canonical owning roots
and scalar coherence first supply an occupied payload, then subheap preservation
recovers its source admission. Foreign invocations similarly retain exact
strong readonly payloads and distinct guards. All remaining guard directions
and domain facts follow independently.

Actual return preserves storage, owning roots, capsule/context/observer fields
and selection. Waiting request matches survive against current owner/guard
state; peer request links and empty-work tests survive the stage change. The
full peer invariant, scheduler, episode publication and history then close.
The result includes successful actual completeReturn, rather than assuming its
success or final Valid. It still requires the three actual storage paths to
derive their prefix facts; those remain the next public-finish obligation.

`MultiTargetFinishAlias` now connects the FIRST actual storage path to that
closure. Original current Valid/Ready, the actual invocation ID and at least
two scalar holders derive a real nonfinal radix release. Its ALL-cell counter
delta matches removal of precisely the invocation root. Complete prefix
Ownership and Consumed are derived, not admitted. Public finish is then total
and returns full Valid through either saved guest or peer authority.

The invocation scalar retains its strong payload; its target stays live after
guard removal. The entire target-owner table and canonical children stay
unchanged. Exactly one scalar holder disappears, and the task observer ID is
preserved. Identifying that observer with this scalar still requires actual
PC0 identity. This theorem does not claim how arbitrary guest code acquired the
additional alias. Astra-high accepted. Final-holder detachment with another
strong payload, then zero-owner canonical retirement, remain next.

`MultiTargetFinishDetach` now proves the actual last-invocation-holder kernel
result, full-handle keyed target decrement and suppression of redispatch by
that target's actual active guard. Actual roots, occupancy and both target-owner
counts derive complete internal released-state Ownership. The still-held guard
keeps the zero-owner target live until retirement; this internal modified
capsule is not a scheduling boundary.

`MultiTargetFinishRescued` connects the SECOND actual path to public finish.
Original Valid/Ready, actual invocation, scalar count one and at least two
strong target owners derive the concrete final scalar release and nonfinal
target-owner decrement. The consumed footprint and Ownership are derived;
actual saved return succeeds and all Valid fields hold. Invocation lookup is
now none, but the target remains live with one fewer strong payload owner and
unchanged canonical children. The observer ID stays allocated; identifying it
with the expired invocation still needs PC0 identity. No new callback is
dispatched. The zero-owner canonical drain remains the third path to connect.

`MultiTargetFinishRetire` connects the THIRD actual path. Current released
ownership supplies every occurrence in the actual canonical list; original
plain admission survives invocation detachment. The actual finite drain is
total, including duplicate IDs and children still held elsewhere. Its maintained
holder decrement matches exactly the removed canonical root multiplicity.
Complete retired Ownership and the consumed footprint follow, so actual public
finish succeeds and returns full Valid with scalar tombstone, zero target owners,
no canonical row and target liveness false.

`MultiTargetCurrentFinish` combines the three exhaustive cases. Any valid
stored running PC2 capsule has a successful valid actual tick for either target
and return site. Callback consumption rejects immediate start/tick/finish replay.
Successful public finish also preserves full Valid without additional readiness
or endpoint assumptions: readiness is recovered from the actual current call.

`MultiTargetCurrentCallback` uses the source next<=2 contract to derive actual
tick totality and complete Valid for ANY stored running capsule. Successful
actual ticks preserve Valid, and waiting/answered capsules cannot tick.
`MultiTargetAsyncProgram` composes the EXISTING action interpreter and runner
for start/tick/request/reply/guarded-resume actions. Every successful supported
program and every successful prefix preserves full Valid, even when a later
action fails. No per-step or final Valid admission is required. This is safety,
not arbitrary-schedule progress: peerPop entry, guest structural operations and
unrestricted select remain separate gates. Astra-high accepted these results.

Next connect the real needsPop peer source through internal position-to-queue
preparation, actual detach/dispatch and fresh peer-return child entry. Preserve
the waiting owner's full rooted capsule. An outgoing reference to that owner's
already-active target must take the suppressed/no-child route, not fabricate a
new child. Preparation itself cannot suspend before its child is installed or
work advances to afterPop. Only then admit peerPop to the schedule composition.

`MultiTargetPeerPopSource` now starts at the real valid needsPop work record.
It derives the exact waiting owner, idle distinct peer, empty release queue,
positive outer alias count and the owner's empty work/guest return. Selected
peer plus actual removeLast gives successful actual preparation and its complete
inventory footprint. Preparation remains internal: awaitingChild is not yet a
valid scheduler boundary without an installed child.

The public pop is connected to its real dequeued scalar release, including
failure. The all-cell equation removes precisely one root occurrence, supplying
a positive scalar count from source Ownership. If that count is one, the actual
outgoing cell is absent from ALL remaining roots, including parked continuation
roots. No source operation or post-pop validity is assumed. Astra-high accepted.

For an outgoing reference to the waiting owner's own target, source ownership
must next derive the no-child result: an alias of the invocation keeps its two
parked holders; a distinct final scalar leaves the invocation's independent
strong payload. Zero target ownership is unreachable from this admitted source.
For a different-target child, derive inactivity from both guard directions and
the actual idle peer before applying fresh-entry storage composition.

`MultiTargetPeerPopWaitingTarget` proves the same-target discriminator from
actual parked roots: the waiting invocation has two holders. A distinct final
outgoing scalar leaves another occupied strong scalar, hence at least two source
target payload owners. Actual public pop is total, advances afterPop and keeps
the exact owner/request and ticket/events without child entry. This execution
lemma alone does not claim full post-pop Valid. The other target's inactive
guard is also derived from both guard directions and the two actual task slots.

`MultiTargetProtectedCapsule` factors current root-based strong payload and
readonly protection across erasure. `MultiTargetPeerPopClosure` derives ALL7
Valid fields from a concrete no-child publication footprint and separately
derived current Ownership. The footprint retains the actual shortened view and
publishes afterPop. Canonical payload survival uses occupied current roots and
subheap preservation; parent roles only shrink. Exact waiting-owner peer links,
guards, scheduler and episode accounting then close.

The source debt law now counts removed.toList, covering a hole with zero debt.
`MultiTargetPeerPopNonfinal` derives actual kernel execution, complete Ownership
and that footprint for any aliased scalar, then full public-pop Valid. No payload
owner changes. `MultiTargetPeerPopHole` uses the same closure for an existing
hole, with no holder release. An empty view is not an existing hole. Astra-high
accepted. Final scalar releases (plain including weak, surviving strong owner,
or new distinct-target child) remain to connect before the general peerPop fold.

`MultiTargetPeerPopOwnerKept` derives the actual final scalar kernel and nonfinal
strong-target release for EITHER target. The ALL-cell root debt matches scalar
cache decrement, while full-handle payload and object-counter deltas agree.
Current Ownership, the no-child footprint and public full Valid follow. The
scalar expires; its target stays live with one fewer payload owner. The exact
waiting owner and its task remain intact.

`MultiTargetPeerPopWaitingValid` closes the same-waiting-target discriminator:
source Ownership selects the nonfinal scalar or independently surviving payload
case. The actual public result is completely Valid, matched afterPop with exact
parked owner/request and unchanged ticket frontier, dispatch history and events.

`MultiTargetPeerPopPlain` handles final-holder plain scalars, including live or
expired raw weak payloads. The actual tombstoning kernel returns the stored
value directly, without a value-copy read, strengthening or weak upgrade.
Every such payload contributes zero strong owners. Thus full public Valid
holds with the scalar absent and BOTH target rows and the whole object-owner
table unchanged. Astra-high accepted. Only genuine distinct-target last-holder /
last-payload-owner child entry remains for admitted nonempty-cell pop; empty
views and schedule admission retain their explicit boundaries.

`MultiTargetPeerChildEntry` now connects the genuine distinct-target last-scalar
holder / last-strong-owner source to the actual public pop. Inactivity follows
from original guard/slot facts; source liveness and scalar coherence authorize
the actual entry. The fresh capsule uses the saved .peer request return site
and its two invocation/argument holders occupy the original arena frontier.
The peer retains awaitingChild, while the exact old owner and its current
waiting-request match survive. The ticket frontier advances once.

`MultiTargetFreshEntryOwnership` generalizes canonical/live-field and exact
root-addition laws to arbitrary targets and return sites. Removing the outgoing
strong payload and appending the new invocation replaces one payload owner,
not two. Actual root debt, scalar cache decrement, fresh two-holder publication
and full-handle owner replacement derive complete both-target Ownership from
the ORIGINAL needsPop source. Astra-high accepted. Full entry Valid is still
next: protect the parked readonly invocation through tombstone/append, recover
all guards/domain/peer/scheduler facts, and prove fresh ticket publication from
original bounded history. Only then apply callback execution and schedule folds.

`MultiTargetFreshEntryControl` derives both current capsule contracts and both
guard directions. The parked argument is distinct from the actual tombstoned
scalar by its full target handle; its allocated original ID also differs from
the fresh append. Its strong readonly payload therefore survives. The child
inherits the old durable observer until actual PC0 establishes its fresh argument.

`MultiTargetFreshEntryPublication` derives the exact episode inventory gain by
permutation, chronological dispatch append, unchanged return history and bounded
unique tickets from ORIGINAL publication/history. Both peer-link directions
and selected-child scheduling hold while the owner remains waiting.
`MultiTargetFreshEntryDomain` closes payload admission, unchanged bounded plain
canonical lists, readonly and observer growth and retained/fresh parent roles.
Shared canonical children survive both tombstone and append. These results join
with Ownership in `MultiTargetPeerChildValidity`: the real public last-owner pop
publishes a child satisfying ALL7 Valid fields without endpoint admission.

`MultiTargetPeerPopValidity` classifies every admitted removable position:
hole, nonfinal scalar, final plain/raw weak, surviving strong owner or genuine
last-owner child. A source-admitted pop is total; EVERY successful actual public
pop preserves full Valid, recovering authority and the real removed position
from its actual preparation. Empty current views reject and retain the exact
immutable input projection. They are not holes.

The EXISTING `MultiTargetAsyncProgram` runner now admits peerPop alongside
start/tick/request/reply/guardedresume. Arbitrary successful finite supported
schedules and every successful prefix preserve full current Valid. No caller
must classify pop cases or assume intermediate validity. Source parsing, guest
structural operations/select and arbitrary guest callbacks remain separate gates.
Next widen native two-worker evidence to overlapping target callbacks and review
the complete framework's claims, provider boundaries and cost contracts.

## Native overlapping targets on two real workers

`formal/experiments/two_target_rendezvous.rs` widens the independent experiment
to two target rows and two actual workers. ONE Arc<Mutex<Vm>> owns the arena,
maintained holder/object counters, task views/frames and callback roots. A
move-only heap-free token carries authority through worker channels. No lock
or VM borrow spans channel send/receive. Publications are serialized; this is
not backend refinement, general parallel collection or atomic weak-upgrade proof.

The actual first peer pop starts B while A waits at PC1. Both guards are active.
B returns through A's exact request, advances awaitingChild to afterPop and
retires before A. Shared canonical children survive B through A's remaining
holder. After reply, A resumes on another worker against the current frontier2
with its original ticket0. That worker resolves local-A and shared-first through
A's selected view; B also observes its own active local-B through its view.
A's next request uses the same ticket/PC with a new request identity. The peer
pops a raw live weak scalar without changing object owners and replies again.
An obsolete acknowledgment is rejected AFTER that new answer, with the peer
idle. The legitimate token remains usable. Both actual local frames restore,
and the shared update remains visible through both task views.

The separate busy-peer path saves B in an actual local frame, pops its plain
replacement, replies to A, restores the saved B into the vacated last position,
and starts B by a real guest pop. A fully matching acknowledgment cannot steal
selection while B runs. B finishes, then the SAME legitimate acknowledgment
resumes A. Rejected handoffs preserve selection, controls, work, events and
frontiers. Guest pop also preflights selected-task identity before view mutation;
a focused regression verifies that a failed call changes neither selection nor
the peer's view. Idle selection itself checks both task slots.

Five tests pass. Two independent temporary mutants fail: dropping the busy-peer
check strands runnable B; dropping request identity accepts the obsolete answer.
The busy mutant's first failure is the scheduler invariant; its later receive
timeout only reports the already failed worker. COW backing is checked with
actual Arc::make_mut byte changes: the peer retains exact original bytes, and
a second mutation of the now-unique backing keeps the same allocation.

```sh
rustfmt --edition 2024 --check formal/experiments/two_target_rendezvous.rs
rustc --edition=2024 -O -D warnings --test \
  formal/experiments/two_target_rendezvous.rs -o /tmp/ruperl-two-target-tests
/tmp/ruperl-two-target-tests
rustc --edition=2024 -O -D warnings \
  formal/experiments/two_target_rendezvous.rs -o /tmp/ruperl-two-target
/tmp/ruperl-two-target
```

The source digest, compiler, five-test output, actual worker observations and
normal run are in `evidence/native-two-target-rendezvous.txt`. The two mutations
and expected failures are in `evidence/native-two-target-mutants.txt`. Censuses
and fingerprints are independent diagnostic work, not operational owner lookup
or switching algorithms. No timing/throughput claim follows. Astra-high reviewed
and independently reran this checkpoint; its three review findings are resolved.
