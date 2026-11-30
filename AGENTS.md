# Codex: ordinary Perl, async and local

The active project on `codex/perl-formal-semantics` is `formal/`, a readable
and Lean-checkable study of efficient async support for ordinary Perl's `local`.
Ruperl development remains paused. Do not edit the sibling ruperl repository.
This branch starts from workbench main; calculator/template history is reference
material. Do not install template hooks or model-tier approval stops.

Read `formal/README.md`, `formal/docs/MODEL.md`, `formal/docs/STATUS.md` and
`formal/docs/WORKPLAN.md`. Consult the specialized chapter before extending a
component. Keep one current handoff here; preserve milestone history in Git and
the development documents instead of appending contradictory "next" entries.

## Scope and working method

- Study ordinary pure Perl, not XPerl. Installed mainline perl-5.44.0 is the
  oracle. Read public manuals and independently authored Perl programs. Do not
  inspect, copy or translate interpreter internals, C/XS implementation or
  headers. Interpreter layouts and ABI/refcount APIs do not constrain the model.
- Distinguish observations, proposed async policies, assumptions, proved results
  and open obligations. A bounded kernel is not a full formalization of Perl.
  Explain every milestone's core-design consequence in CORE-DESIGN.
- The primary agent implements. The user authorizes Astra-high for planning and
  milestone review, not routine development. Other delegation needs an explicit
  request. Favor composed actual executions over theorem-count growth.
- The user requested sustained completion work. Commit and push verified
  checkpoints and continue; do not end work with a final answer per milestone.
  Pushing this formal branch to origin is authorized. PRs or messages to other
  people require their own authorization. Run git push as a standalone command
  so the approved prefix works with restricted network execution.
- Stage each new file immediately. Commit coherent increments regularly with
  git-compose-commit --subject and body options, never git commit -m. Subjects
  describe outcomes, fit 72 columns and omit final periods. Wrap body prose at
  72 columns. Report an unavailable composer instead of substituting a method.
- Use Perl/Lean for repository tooling; no Python dependencies. The isolated
  std-only Rust backend experiment under formal/experiments is permitted and
  remains separate from paused ruperl production work. Keep build plumbing small.
- Use pinned Lean 4.36.0 and standard libraries. No sorry, admit, native_decide,
  custom axioms or unsafe proof escapes. The audit accepts only propext and
  Quot.sound. Record actual checker runs. Regenerate audit inventory on changes.
- Oracle observations must remain independent of model output. Retain source
  and executable identities, stream bytes and status. Use builtin weak
  operations in pure-Perl probes; avoid XS utility modules.

## Verification

From the repository root:

```
make formal-test formal-oracle formal-review LAKE=/home/demerphq/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake
```

After adding/removing named theorems, run `perl formal/tools/audit.pl --write`.
After a passing strict run copy `build/formal-proof-audit.txt` to
`formal/evidence/proof-audit.txt`. The review is `build/perl-local-async.html`.
Source inventories and old observations are not proof that a new run passed.
Do not silently broaden the accepted axiom set to satisfy a library lemma.

Constructive proof pitfalls: generic Nat ordering/BEq instances can import
Classical.choice. Use direct membership constructors or local constructive
ReflBEq/LawfulBEq where necessary; singleton publication uses
List.mem_cons_self. For impossible arithmetic followed by Exists/record goals,
prove `have impossible : False := by omega`, then `False.elim impossible`.
Use constructive Fin equality. A successful build is not a passing axiom audit.

## Semantic guardrails

`local` restores bindings, not the heap. Preserve ordinary body effects through
normal/exceptional exit. Capture the final container/selector once; ancestor
rebinding must not retarget cleanup. Package-stash isolation alone does not
cover `$foo[1]`, `$foo[1]{bar}[2]` or lexical hash element localization.

Maintain one authoritative tagged restoration order. Prove actual completed
trace and pending suffix; keep unsupported frames pending. Unsupported model
results are not Perl exceptions. Option failure alone records neither a prefix
trace nor a rollback guarantee. Prepared frames do not prove source arming,
lexical extent, reentrant handling or cancellation delivery. Arming needs an
operational prefix law, not a relation that can erase observable installation.
Do not dispatch both an old restore handler and a new frame. Attribute failure
through the first actual scope restoration; identical older labels may recur.
Distinguish an inner reentrant callback stalled on unsupported restoration from
the outer engine's blocked flag; see REENTRANCY.

Callbacks resume on the current shared heap/frontier. Use post-tick context for
older cleanup. Fresh ticket IDs alone do not exclude replay: relate actual
positions, active occurrence, code registration and saved caller PC. Callback
closures/backend temporaries need complete roots; allocation bounds and stack
order do not prove root completeness or GC safety. Ordinary `@_` contents may
change while invocation ownership remains independent. Readonly applies to the
actual argument scalar, not its referent. Explicit guest calls differ from
suppressed automatic redispatch of the same active object.

Preserve deterministic observable destruction and weak references. Separate
scalar-holder multiplicity, strong value occurrences, weak observers, object
owners and physical COW backing counts. An occupied scalar owns its payload
once despite multiple aliases; independent copied values own their referents.
Ghost history owns nothing. Prove every holder resolves and every occupied
scalar has a holder. Root sets are insufficient; count multiplicity.

Acquire incoming ownership before releasing the actual old value, including
self-assignment. Localization moves the old holder into its frame. Restore the
saved identity before releasing the actual displaced cell; that cell may differ
from the original temporary. Saved signed array selectors use current shape;
shifting can move a temporary that must survive scope exit. Duplicated positions
count individually without duplicating the scalar's payload owner.

Weak reads/copies consult current generation/liveness; buried saved weak values
stay weak. Expired occupied weak/undef copies produce undef; missing cells fail.
A nonowning scalar observer may point at a tombstone, but must name an allocated
ID. Current arena IDs do not reuse; fresh generations and native atomic weak
upgrade remain separate obligations. Weak object references stay live during the
admitted destructor and clear on retirement. Host Arc::Weak alone is not this
VM contract. General resurrection, cycles, destructor errors and global/parallel
teardown remain distinct from ordinary tied cleanup.

Track topic, argument and other alias families (ALIASES). Read/write through
actual captured or loaded identities, not literals that can hide bad selection.
Shared read-only peer holdings are not hidden local capture/value registers.
Scalar topology alone does not establish object-generation validity or global
last ownership. Explicitly state cross-task destructor/view context as a proposed
async policy where ordinary Perl has no oracle.

Root inventories and global ownership folds are proof/initialization work.
Actual releases use maintained radix counters. Establish cache deltas from real
operations; preserve older payloads as well as root bounds. Allocation-only
preservation differs from intentional writes, which need explicit footprints.
Do not count detached outgoing payloads as additional independent owners.
During detachment the outgoing value can still await dispatch: counted/coherent
storage does not imply already balanced object ownership at that prefix.

Capability separation is not a Perl type restriction. The bounded target's
children are plain; parent/lvalue roles cannot inject strong target references
into that child domain. Do not add runtime root censuses for this invariant.
A retained outer A differs from tracked child B; B canonical holds B's own fields,
not an owning stale shadow of A. Hidden owning bases can pin removed children.
An abandoned private snapshot can lose ordinary edits. Never fix that by
restoring an entire stale root, which discards unrelated writes.

Selecting retained contexts preserves their actual views, frames, queues and
heap. Separate structural-view isolation from shared scalar mutation. Source
ref aliases dereference through the caller's admitted view. Fresh admission needs
an authorized unlocalized donor; weak identity alone does not create a view.
Same-task yield/resume must retain the existing view. Ordinary structural
rebinding is not ordinary scalar assignment. Explicit view admission and final
release context are proposals, not default Perl cross-task semantics.
Canonical fallback must not hide a missing admitted view. Loaded identity
borrows cannot escape or span suspension until rooted. Render actual stored
weak observers through their registry, not cfg.target's liveness bit alone.
After an inherited base cell dies, no reset/erase, empty-view spawn or ID reuse
is admitted without a new live-root admission proof.

Keep costs separated: switch, task creation/admission, lookup, mutation, release,
encoding and instrumentation. Key-path bounds exclude list append/history/
integer costs and native atomic synchronization. No unqualified constant-time
or no-scan claims for whole operations. Ordered final release work may be linear
without charging it to context switching.

## Current joined construction

MixedLifetime has one scalar arena, incremental holder/target counts, generation
registry and tagged HASH/ARRAY restoration frames. Full supported command and
finite-schedule invariants are checked. Specialized parent-cell/view models
remain useful boundaries; they are not general mixed-graph teardown proofs.

FramedOwnership retains external roots by pure projection, not a second mutable
ledger. FramedWellFormed is the single callback ownership/domain/native/ticket/
history/registration contract; ordinary WellFormed specializes retained=[].
Parent frames save actual target/task/PC and hand off one shared runtime. Generic
no-private child body/argument clear/local unwind/return/finish and singleton
cleared-parent release are checked. General parent readonly argument/scalar-ref
construction, scalar weak generations and ancestor private retirement stay open.

StructuralArrayLifetime currently has one retained A, one tracked B, one
current optional-cell sequence, saved array frames and real cleanup queue over
the same arena. Ready is inactive with empty callback internals but may have
queued cleanup; guest quiescence requires an empty queue. Running has registered
code, framed boundary, no-private continuation and outer layout. Layout captures
A separately from B, frame targets and allocated observer bounds; it does not
assert A=cfg.outer. Preserve the actual captured A identity.

Every successful default cleanup step/drive prefix and callback schedule,
including pause/resume/body/finish, preserves full Valid/Running without endpoint
assumptions. The exact callback is [observe, clear, finish]. Finite actual finish
is total from admitted Ready, at most five outer executor steps per queued
holder; internal argument/canonical cleanup can still loop. No progress claim
for arbitrary paused/bad-PC Running or arbitrary guest DESTROY. Two-tail return
keeps [3,4], then [4], then []; quiescence occurs only after both releases.

Nine actual guest operations now publish Ready: text localize/push, resolved
leave, shift/pop/prefix splice/clear, outer alias and scalar observation.
Successful publication has total valid cleanup. AdmittedProgram is dynamic
execution-dependent publication support, not a syntax-only checker; it does not
assume finish succeeds. Finite admitted programs from a quiescent Ready input
return quiescent Ready. The localize/shift/leave/pop program reaches the existing
151 oracle-compared state using only an admitted initial language heap. Scalar
capture/drop APIs are outside this unified nine-command theorem. Source parsing,
arbitrary callbacks, general graphs and multi-task structural visibility remain
outside this construction. Negative out-of-range153 and callback-visible
outer-shape159 remain explicit fidelity boundaries, not silent departures.

## Native evidence and next work

The std-only Rust retained-view experiment is single-worker Rc trie/scalar
identity plus COW Arc string backing. Five tests include 6000 independent map/
stack operations and weak-only liveness observers. Fifty-four selector configs
and eighteen restoration-memory sweeps are recorded in NATIVE-VIEWS. Selection
is descriptor/address selection, not scheduler resume. Exhaustive local/leave
restoration can retain one private node tree per task despite equal scalar
bindings and empty frames. Second sweep stabilizes; retirement reclaims all.
No parallel, guest-destruction or Lean backend-refinement claim follows.

Latest strict checkpoint: 1955 named theorems, 485 build jobs, 69 live Perl
probes, 53 executable comparisons. Astra-high accepted162 and164. See STATUS
and WORKPLAN for verification and remaining gates. Keep historical milestones
in Git and the development chapters; this is the current implementation handoff.

SV1 has two explicitly admitted structural contexts over one current Runtime2.
Saved scalar writes are shared; shapes are private even without local. Native
roots already include all native tasks. Ambient roots contain only peer outer
contexts and may overlap selected roots; count occurrences, not distinct IDs.
Generic-size focused drain preserves selected task, monotone arena and reduced
child roles, recomposes ReadyPool/global ownership and preserves peer contexts.
Shared reads may change. Guest publication, quiescent switches and finite
admitted programs compose with total cleanup. The ten-action SV1 witness derives
its endpoint from initial ReadyPool only. No implicit view admission or default
cross-task semantics follow. Plain-write lemmas do not bypass actual guards.
SV1's ordinary selection API remains guest-quiescent. A separate capsule/
request-reply adapter now admits guarded plain peer work during a finalizer;
runtime task-count generality alone did not establish this behavior.

StructuralArrayLengthStaging adds nonowning metadata derived at publication
from physical removed positions, before filtering holes. Prefix length commits
before the final physical position; clear callbacks retain old length. Repeated
IDs do not identify positions. Actual callback entry samples length and actual
execution retains it. Only successful staged finish commits final metadata;
raw quiescence does not. Marker-count alignment alone does not prove arbitrary
plan fidelity. Generic prefix/driver lifting and total finish reuse full Valid.
Probe163 compares sparse cases. No stale owning A shadow or fake hole holders.
General callback element access/mutation and three-target159 remain open.

Independent strong copies load actual selected values and acquire native owners.
Full copy-drop covers nonfinal decrement and actual last-owner entry. Outgoing
payload debt is transient, not an extra owner or balanced Ready. Total default
cleanup and actual current-length samples compose after staged completion.
Probe161 compares24 cases with separate mutation/drop/later-clear intervals.
Weak observations resolve actual selected lexical bindings, never a fixed ID.

NegativeLocalRetention has opt-in observed544 and separate unsupported policy.
Only originally existing fromEnd selectors with positive distance and current
length below distance enter the carrier path. Move only the actual head saved
Loc occurrence, preserve runtime/counters/shape/events and allow older unwind.
Carrier roots are real owning occurrences outside optional A access; no copied
value, inferred interpreter mechanism, default language decision or post-END
release rule follows. Retention may grow. Forgetting empty A access is not a
proof of A finalization. Every guest .leave routes through the selected policy.
Actual source entry establishes frame provenance; Valid alone does not. Nonexit
transport requires actual publication and arena monotonicity, not endpoint
Valid. Probe165 checks older positive restoration after negative underflow.
Probe162 compares all30 d=1..3/n=0..4 normal/throw cases, original saved identity,
unchanged fillers, actual later destruction versus retained weak survival.
Lengths and labels are finite types; unsupported lengths cannot be relabeled.
Normal/throw labels share the admitted restoration tail; END projects separate
retained states, not a general exception/END or global teardown interpreter.

FramedDefaultCallback takes native runtime and arbitrary retained roots only.
Fresh unpaused PC0/nonempty arguments/default observe-clear-finish/no-private
entry gives full preservation, footprints and three actual ticks. Structural
cleanup delegates and supplies its own fourth handoff. General paused or
arbitrary-code termination is not claimed. RetainedScalarWrite uses this core
when outer=None: actual observer lookup/writability, actual undef publication
BEFORE old payload dispatch, unchanged carrier holders. Observer is access
identity, not owner. Generic write permits any live observed writable cell;
fixture proves retained membership separately. Probe164 checks four cases and
expanded active-ticket/objectweaklive/cellalreadyundef state, later live scalar/
dead referent, exactly one event and second-write validity/no redispatch.
Irreducible closed snapshots improve elaboration without proof escapes.

Current capsule adapter implements the peer-dependent gate below, before
multi-object widening. Use one shared heap/frontier, runtime-free task-owned
callback capsules and an authoritative target episode guard/history. Prove a
bidirectional one-active-target/ticket/owner-capsule association and consuming
scheduler-mode transitions; no simultaneous runnable/resumable copies. Focus
native Aligned on the callback owner while scheduler selection can name a peer.
Rehydrate only against CURRENT heap, then commit all returned heap effects.
Count native roots, both contexts and actual capsule invocation/arguments/locals
once. Private retirement metadata must not duplicate children already owned by
a current task view. Guard actual peer plain writes against readonly cells and
strong payloads; exclude another death initially. A real outstanding request
and actual peer acknowledgement enable exactly one resume. Keep releasing task
synchronous to callback result while allowing the pool to progress. Prove the
trace before a std-only two-worker rendezvous experiment with no lock/borrow
held across suspension. Second targets, cancellation, resurrection races,
fairness, full source providers and native atomic weak upgrade remain separate.

TaskFinalizerCapsule/PeerWrite/Rendezvous/Laws/Examples now implement that checked
one-target seam. Exact native inventory/owner round trip, current-heap focus and
full FWF peer plain write are generic. Request/reply/resume modes and guards
block early or duplicate advancement; native default ticks preserve FWF and
advance once. Actual local entries and last release derive a full six-action
schedule from initial ReadyPool. Both local views/readonly argument survive,
peer write is current, weak target stays live while parked and retires once.
Boundary is native FWF, not provenance for arbitrary handwritten Pool modes.
Actual source entry and state-threaded run supply provenance in the witness.
No new Perl async oracle. ASYNC-FINALIZERS is the review chapter. The std-only two-worker channel/rendezvous experiment now passes below;
Astra selected the two-target overlap as the next architectural gate. No general callback/second
active target/cancellation/weak-upgrade race support is claimed.
Astra accepted the seam. Native transport must additionally reject a delayed
reply for request1 during request2 at the same ticket/PC; explicit request IDs
or per-request channels are required. Raw Lean reply directly consumes the
waiting phase; the transport APIs below now check explicit message IDs. guestReturn is a gated runtime
inspection, not a general guest-step implementation. Keep these limits explicit.

Native finalizer_rendezvous.rs now passes3 tests with rustfmt and -D warnings.
One move-only runtime-free capsule migrates from worker0 to worker1; actual
channel rendezvous twice at one ticket/PC, no lock/borrow across send/recv.
Both active local views and readonly argument survive, then actual locals
restore after native completion. Incremental counters have an independent
verification-only census. Explicit deliver/request and resumeFromAck/ack IDs
now exist in Lean and authoritative actions. Stale first acknowledgment is
rejected both before and AFTER second reply readiness. A temporary weakened
exact-identity guard fails the focused Rust test. Invalid peer rejects before
mutation. Evidence records compiler/source digest/tests/run; timings include
validation and scheduling, not selector cost/throughput. Astra accepted.
Next implement the two-target overlap gate in WORKPLAN/ASYNC-FINALIZERS: one
heap, per-target identity/generation guard table, A parked while peer dispatches
and finishes B, then resumes A. Keep distinct capsules/roots/tickets/readonly
arguments and weak expiries; preserve singleton projection. No independent
per-target heap copies. General callbacks/graphs/cancellation/native atomic
weak upgrades still have their own obligations.

ReferentDispatch now factors resolved-handle → keyed owner decrement → keep /
suppress-own-active / begin-own-inactive. It creates no owners/arguments. Generic
point-counter delta and guard locality check. ReferentDispatchSingleton uses
Unit keys/current actual beginEpisode and proves exact Native.dispatch/dropCell
equality for ALL inputs/failures, leaving existing Native as reference. Both
new adapters will use the kernel. This is not a two-target table projection
or full callback overlap proof. Next construct shared arena/per-target rows and
busy-task atomic rejection, then B finish → pending peer action → A reply. Keep
A row/control/roots/request/liveness while shared frontier/history advance.
Astra accepted exact singleton adapter compatibility (complete Option Runtime,
no validity premise). The later two-target representation projection remains
separate. Resolve full handles including generation before selecting a row.

MultiTargetFinalization/Laws now implement the initial shared two-target entry
prototype: one arena/holder table/owner radix table, per-target canonical/live/
guard rows, per-task context/capsule/peerWork and shared frontier/history. Resolve
full handles; changed generation at same index rejects. EntryFootprint proves
fresh append, +2 scalar holders/+1 target payload owner, unrelated rows/tasks
unchanged, selected binding/context/peerWork unchanged, and cap.returnTo=site.
Actual busy-task last-holder/last-owner release rejects; commitDrop failure
projection is exact INPUT preservation, not imperative rollback or guest success.
Astra accepted. Next extend atomicity to the WHOLE peer pop (pre-pop view and
peerWork must survive failure) and establish .peer return site from A's actual
matching request/stage. beginEpisode is internal; caller must supply actual
last-owner/return-site provenance. Full ownership/guard↔capsule bijection,
callback opcodes, B return→pending peer→A reply, overlap witness and singleton
representation projection remain. Current strict1955/477/69/53 passes.

MultiTargetPeerOperation/Laws now close the WHOLE peer-pop caller boundary.
Actual parked owner request/guard and peer needsPop work match; busy peer rejects
before view changes. removeLast moves the actual holder into Context.releases,
preserving GLOBAL multiplicity/cells/counters/rows and A's whole task. Source
peer is idle, preparation preserves that callback absence/selection. Late failed
dequeue/drop/dispatch returns None and failure projection retains PRE-POP input.
A newly installed child has returnTo=.peer the actual matched request, from
generic dispatch/drop return-site framing. Astra accepted1955/481/69/53.
Next callback start/observe/clear/finish and child return awaitingChild→afterPop
ONCE while A remains parked; then peer write/reply and resume A. Full new global
ownership/guard-capsule bijection, overlap trace and singleton projection remain.

MultiTargetCallback/Laws now implement start/default observe/clear/finish and
actual saved-site child return. Invocation drops while target guard is active;
zero stored owners retires canonical, positive stored owners rescues. Public
finish binds ACTUAL stored capsule and matching awaitingChild work; advances
afterPop once, A matchingWaiting remains true, child callback disappears.
Repeated finish/tick/start reject. Astra accepted1955/485/69/53 protocol seam.
Next peer actual write/reply + full identity owner resume, then global invariant,
overlap witness and singleton projection. Do NOT infer actual rescue ownership
from cached count without count exactness. releasePlainMany rejects only a
DETACHED strong payload: nonfinal shared cell can pass without loading it.
Require independent global canonical-plain domain, full ownership and guard/
capsule bijection. Full A payload/control framing through B cleanup and generic
callback preservation/totality are not yet proved for this representation.
