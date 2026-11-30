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

Latest strict checkpoint: 2394 named declarations, 621 build jobs, 69 live Perl
probes and 53 executable comparisons. Complete axiom audit and live oracle pass.
See ASYNC-FINALIZERS for the readable current construction and its limits.

SV1's generic protected cleanup and finite admitted programs remain checked over
actual peer roots. Structural length staging uses nonowning physical-position
metadata, including holes. NegativeLocalRetention's opt-in observed544 policy
moves actual saved holders into real owning carriers; unsupported stays separate.
Probes162/164/165 cover thresholds, post-exit write and older restoration.
Survival through END is observed, not a global teardown policy or proof.

The single-target capsule/rendezvous seam has generic native FWF boundaries and
an actual std-only two-worker channel experiment. Runtime-free move-only control
migrates; transport IDs reject stale messages at the same ticket/PC, even after
new replies. Three Rust tests and a weakened-guard mutant discriminate the check.
No lock/borrow spans suspension. This is not backend refinement or atomic native
weak upgrade, and it is still SINGLE-target; widen only after async composition.

MultiTargetFinalization uses ONE arena, holder/owner radix tables and frontier,
two canonical/live/guard rows and two task-owned heap-free capsules. Full handles
include generation. Busy entry/drop/peer-pop rejection preserves the immutable
pre-operation input through an explicit failure projection, not guest success
or imperative rollback. Child return sites come from the actual parked request.

The actual 22-action overlap parks A, starts/completes B through the peer's real
last-owner pop, replies, resumes A against CURRENT storage, completes A and
restores both locals. All23 checkpoints have computed FULL Valid including
all-Nat scalar multiplicity/both-target owners and bidirectional peer links.
Those are finite certificates, not generic command preservation. Durable argument
observers survive capsule return as allocated tombstone IDs. They own nothing.

The authentic 15-action handoff regression keeps B in a saved frame, replies A,
restores/pops B and rejects A's early handoff. Raw resumeMatched identity-only
bypass steals selection and strands B. Public resumeAck requires selected peer
callback/work idle; Action interpreter calls guarded public resume only.

The singleton projection compares whole Option entry/dispatch/drop/registration/
observe/default clear/both finish outcomes. Actual return history, consumed cap
and durable observer are compared too. Captured outer roots are proof-only
holdings, not guest capture-index or native private-view equivalence. Canonical
labels are text-only even for live weak heads. Finite3text initial public runs
connect the real removal/debt to the old dispatcher and generic native FWF.
Direct symbolic String normalization may explode; use generic structural proofs.

Generic ORIGINAL source ownership derives actual fresh argument0->2, arena+1,
exact ticket/capsule, register/observe/clear1, real final invocation removal,
total plain canonical drain and actual guest return. All-cell finalcount plus
canonical multiplicity plus popped occurrence equals originalcount. ACTUAL root
matching recovers complete both-target Ownership. Retained stored payloads stay;
weak observations consult retired rows and may become undef. Canonical children
must separately be plain; rejecting detached strongs alone does not enforce it.
Escaped invocation scalar aliases (>1 holder at finish) remain outside this lift.

MultiTargetGuestControl/Ownership/Peers/Guards/Domain/Validity recover ALL Valid
fields at each actual uninterrupted FIRST-target/GUEST-return default phase from
ORIGINAL Valid and actual supported removal, separate last-holder/last-owner
facts and inactive guard/canonical. Plain children follow from source domain.
Both canonical rows/shared children and duplicate IDs are covered. Prefix
suspension guarantees need NO future drain (conditional Drain only at returned).
TWO-task guest availability excludes waiting-owner work; answered foreign caps
stay parked with actual readonly strong argument/request/control. This exclusion
does not generalize to larger pools with independent rendezvous.

MultiTargetSymmetry/Entry/Callback/Finish/Validity rename logical targets only.
Physical handles/payloads/arena/holder table remain unchanged. Owner root-subtree
swap, whole actual acquire/fresh/begin/dispatch/drop/public pop/registration/
argument+canonical cleanup/completeReturn/finish/tick Options commute INCLUDING
failures, for arbitrary targets/return sites/input states. Entire config/state
involution checks. ALL Valid fields survive; active-row inventory uses Perm,
chronological dispatch/return order stays. Constructive Nat equality instances
avoid Classical.choice in membership. No axiom budget widening is allowed.

MultiTargetDefaultGuest derives ORIGINAL-state public pop/start/three-tick trace
with all5phase Valid for EITHER target by transferring the first proof through
exact symmetry/involution. ObservedContinuation exposes actual running PC1
capsule, target/ticket/invocation/args, registered/unpaused/selected and current
associated=true. Peer availability stays separate (foreign answered caps valid).
Do not mistake uninterrupted phase helpers for arbitrary-interleaving safety or
restore historical storage after a legitimate peer write/frontier advance.

MultiTargetControlFrame now proves ACTUAL request/resume keep current storage,
exact owning roots, contexts/observers/readonly IDs and chronological records.
The frame derives whole Ownership/domain/publication/history only; guard/peer/
scheduler fields need independent proofs. MultiTargetResume now proves ACTUAL
successful resumeAck preserves complete CURRENT-state Valid from original Valid
and actualSome alone. Its idle-peer preflight is essential; raw resumeMatched
is not covered. No old entry heap/frontier is supplied.

MultiTargetRequest now proves ACTUAL successful requestPeer preserves complete
CURRENT-state Valid. Waiting owner at PC1 and selected peer needsPop work publish
together with the SAME full request. Actual matching/alignment and both guard
directions check. Request counter+1; heap/holders/finalizer frontier unchanged.
ObservedContinuation plus distinct idle peer/noWork derives a successful valid
request. Source work exclusion uses TWO tasks, not a larger independent pool.

MultiTargetPlainWrite now preserves ALL Valid through actual loaded plain-to-text
replacement, occupancy/all strong-owner counts/protected argument association.
MultiTargetReply proves ACTUAL successful reply complete CURRENT-state Valid and
conditional totality for matched afterPop peer/current writable plain cell.
Exact view-resolved scalar and every resolving task view see text; unrelated
payloads, holder/owner tables, frontiers, history and events stay. Mismatched
requests yield wholeNone/exact immutable input projection, no write/ack. The
actual forward write feeds acknowledgment on UPDATED storage, never old restore.

MultiTargetControlStep factors current runnable control progress, preserving
actual matching/whole peer links incl.awaitingChild when target/site stay. Root
equality and allocated nonowning observer give storage/domain/accounting; guard
contract and scheduler are separate. MultiTargetCurrentBody proves actual start
and PC0 observation FULL Valid/totality for either target/site. Actual PC0 proves
observer/invocation identity, unlike rawValid's boundedID. Current valid PC1
request totality no longer needs any historical entry state/frontier.
MultiTargetCurrentClear derives ATLEAST2 holders from actual invocation+@_ roots
and real extra+2->extra+1 clear execution, retaining strongscalar/observer ID.
No clear-success/postcount premise. Full current clear Valid/totality now check:
actual global+parent root delta matches actual nonfinal decrement for ALL cells,
complete Ownership/domain/guards/peers/scheduler/accounting recovered. Additional
aliases remain. Observed identity is explicitly carried for liveness conclusions.

MultiTargetFinishSource derives current PC2 readiness and THREE ownership cases.
MultiTargetFinishPrefix checks internal Consumed footprint, root protection of
foreign strong readonly arguments, saved guest/matched-peer return authority,
actual completeReturn totality, exact ticket debt repayment and retained prefix
Ownership. Prefix is NOT Valid or a suspension boundary. Per-branch footprint
and Ownership are still to be derived. MultiTargetFinishClosure now derives
actual completeReturn success and ALL7 Valid fields from that source seam,
including canonical rooted payload admission and exact current peer matching.

MultiTargetFinishAlias now derives actual nonfinal invocation release, Consumed,
Ownership and successful public finish/ALL7Valid from ORIGINAL Valid/Ready plus
actual invocation and cache>=2. Scalar+target survive, whole owner table and
canonicalchildren stay, actual holdercount drops1, observerID stays. BOTH sites.
No guest reachability or observer identity is silently assumed.

MultiTargetFinishDetach derives actual finalscalar tombstoning and real target
owner decrement with guard-suppressed redispatch, plus internal released Owned.
MultiTargetFinishRescued derives successful publicfinish and ALL7Valid when
cache1 andtargetowners>=2: scalarNone, targetlive, owners-1, canonical/observer
kept. Inputs originalValid/Ready and actualcounts; no after admission.

MultiTargetFinishRetire derives total real canonical cleanup, exact occurrence
root/counter delta, retiredOwned/Consumed and actual zero-owner finishValid.
CurrentFinish unifies ALL3cases; CurrentCallback derives total actualtick/Valid
for ANY stored runningcap (next<=2), successfultickValid and parkedtickNone.
AsyncProgram folds EXISTING runner start/tick/request/reply/guardedresume with
actualSome and sourceValid, derives Valid at all successfulprefixes eveniflater
fails. PeerPop/gueststructural/select are EXCLUDED pending source proofs.

PeerPopSource now derives original needsPop authority, totalactualprepare with
selectedpeer and realremoveLast, allrootoccurrencedebt and exactpublicdequeue/
release. Sourcecachepositive; cache1 excludes outgoingcell fromALLremainingroots.
Prepared AwaitingChild is INTERNAL, not yet valid without child.

WaitingTarget derives actualsame-target nochildpop, preservedowner/matching
and nofreshdispatch; othertargetinactive frombothguarddirections/2slots.
ProtectedCapsule factors rootedStrong/readonly protection throughSubheap;
PeerPopClosure recoversALL7Valid frombranchOwned+actualpublishedFrame. Source
optionalholderDebt handlesholezero. Nonfinal andHole derive theirrealpublic
Some+Owned+Frame+ALL7Valid; no payloadowner changes. Emptyview nothole.

OwnerKept derives scalar1/targetowners>=2 actualpublicpop/ALL7Valid, scalar
tombstone andtargetlive withowners-1. WaitingValid closes SAMEwaitingtarget
pop fullValid, exactowner/matching andno newfrontier/DD/events. Plain derives
finalrawweak/undef/text scalar pop completeValid, no valuecopy/upgrade,
WHOLEowner table andBOTHrows unchanged; actualstoredvaluekernel.

PeerChildEntry derives realpublicSome+actualfreshchild atCURRENTfrontier,
2holders/Strongscalar, savedpeer site/AwaitChild andexactoldowner/matching.
FreshEntryOwnership generalizes anytarget/site canonical/live/root+2 laws and
derives WHOLEboth-target/allcell Ownership fromsourceactualroot/payloaddeltas.
Wholeentry ALL7Valid nowjoined below. No oldguestavailability assumption used
forwaitingowner.

FreshControl checks child/oldownercaps andALLguards, protecting oldStrong
readonly throughREALtombstone+append. FreshPublication usesinventoryPerm and
ORIGINALboundedhistory forfresh ticket/ALLpub; exactpeers andsched. FreshDomain
keepscanonicalplain/bounds andparentrolesoldorFresh. ChildValidity JOINS ALL7
fromORIGINALsource, actuallastcounts/remove/entry; publicwrapper DERIVESentry.
PeerPopValidity exhausts ALLremovedOption/payload/countcases toderive total
admittedpop, successfulPUBLICpopValid (authorityrecoveredactualprepare), and
emptyviewNone/commitinput. AsyncProgram includespeerPop withFULLsupported
successfulprogram/prefixValid; Sourceimport nowCurrentCallback toavoidcycle.

NEXT: native TWOtarget/TWOworker overlap andadversarialhandoff evidence, then
cohesiveframework review/providercoverage/costcontracts/implementationgates.
child entry and no-child routes (including outgoingwaitingownertarget guarded
suppression). Then include admittedpeerPop in schedulefold; then nativeoverlap.
The three intended outcomes are: surviving invocation scalar alias
keeps scalar+target live; final invocation detach with another strong payload
keeps only target live; absence of both triggers total canonical retirement.
Each consumes currentcap once and returns to actual guest/matched peer site.
Do not import fresh count2->1->0 assumptions. Observer expiration/liveness needs
the actual PC0 identity carried forward, not merely bounded rawValid IDs. Then
.peer source release/return with matched needsPop->awaitingChild->afterPop,
then fold supported interrupted schedules. Only then widen native overlap.

Same-task nested callbacks, arbitrary guest code, full source/provider
integration, general strong graphs, resurrection/cycles, exception/cancellation,
atomic weak upgrade, larger task pools and general parallel teardown remain
separate gates. Maintain honest bounded claims. Root folds are proofs only; no
runtime census. Separate switching cost from histories/append/integer work,
allocation, final release and synchronization. Use complete strict builds and
-DautoImplicit=false when checking direct proof probes.
