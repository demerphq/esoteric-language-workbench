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

Latest strict checkpoint: 2191 named declarations, 553 build jobs, 69 live Perl
probes and 53 executable comparisons. Both the axiom audit and live oracle pass.
See ASYNC-FINALIZERS for the current async construction and its limits.

SV1's earlier generic protected cleanup and finite admitted programs remain
checked over actual peer roots. Structural length staging uses nonowning
physical-position metadata, including holes; successful staged completion is
stronger than raw quiescence. Probe161 covers independent copied owners and
separate mutation/drop/later-clear intervals. NegativeLocalRetention's opt-in
observed544 policy moves the actual saved holder into a real owning carrier;
unsupported policy stays separate. Probes162/164/165 cover the threshold matrix,
post-exit scalar write and older restoration. Survival through END is an
observation, not a global teardown or default language-policy decision.
FramedDefaultCallback supplies native-only default three-tick completion;
RetainedScalarWrite uses carrier roots without inventing an outer array.

The single-target capsule/rendezvous seam has generic native FWF boundaries and
an actual std-only two-worker channel experiment. Runtime-free move-only control
migrates between workers; explicit transport request IDs reject stale messages
at the same ticket/PC, including after a new reply. Three Rust tests and a
weakened-guard mutant discriminate that check. No lock/borrow spans suspension.
This remains an experiment, not backend refinement or native weak-upgrade proof.

ReferentDispatch factors keyed owner decrement/own-target guard decisions.
ReferentDispatchSingleton equals the old actual native dispatch/drop for every
input and failure. This exact kernel adapter is NOT the new representation's
singleton projection. MultiTargetFinalization now has ONE arena, holder/owner
radix tables and frontier, two canonical/live/guard rows, and two task-owned
heap-free capsules. Full handles include generation. Entry proves fresh argument
+2 scalar holders/+1 payload owner and unrelated row/task framing. Busy entry
and whole peer-pop rejection preserve the exact pre-operation input through an
explicit failure projection; this is immutable publication, not guest success
or imperative rollback. Child return sites come from the actual parked request.

The actual 22-action program now parks A, starts and completes B through the
peer's actual last-owner pop, replies, resumes A against the CURRENT shared
heap, finishes A, then restores both locals. All 23 checkpoints have computed
full ownership (all Nat scalar IDs and both targets), guard/capsule association,
plain canonical domain, bidirectional peer links, scheduler selection and
unique episode accounting. Actual weak bindings expire B before A; durable
nonowning argument observers survive capsule return and observe tombstones.
Readonly invocation and mutable argument-list holders remain independent.
These are execution-specific certificates, NOT generic command preservation
or totality for the new representation. No new Perl async oracle exists.

Astra found an alternate scheduler path: peer replies, then enters another
callback before A resumes. Public resumeAck now requires the selected peer to
have no callback or pending work. The authentic 15-action regression keeps B
in a real saved frame, replies, restores/pops B and rejects A's early handoff;
B then finishes and A resumes. A raw internal identity-only bypass demonstrates
the old scheduler violation. The Action interpreter calls only guarded resume.
Generic public handoff laws prove selection and peer-idleness preconditions.

The new representation's first-target singleton projection now checks complete
entry/dispatch/scalar drop, registration, observe, default clear and both finish
outcomes, including failures. First-owner radix-subtree projection preserves
actual counters. Captured outer roots are proof-only scalar holdings, not guest
capture-index API equivalence or native private child views. Entry's text-only
label agrees for ALL canonical payloads, including live weak heads. The weak-head
regression includes a raw-detach event differential and actual public pop that
removes the structural holder. The raw differential is not a completed source
state. Native observedIndex is zero; do not copy one heap per target.

Finish compares projected runtime plus ACTUAL return history, cleared callback
slot and durable observer. The terminal cursor is a proof-only shell for the old
representation. Actual guest return/no peer work/no private retirement/empty
argument locals are required. Clear assumes one argument with two holders;
finish assumes invocation holdercount1 and positive target owners, then covers
both zero-owner retirement and surviving OTHER payload owners. Escaped aliases
to the invocation scalar (>1 holder) remain outside this bridge.

A ten-action initial public run now derives entry/registration/three ticks/local
restoration for three finite text configurations on one topology. Actual source
supplies invocation identity and holder2→2→1→0. Full projected native FWF at
registration is proved, retained=[]; generic three-tick witnesses are identified
with actual projected source ticks and terminal state. The public last pop also
connects through its correctly staged debt to the OLD dispatcher before entry.
This is finite integration, not arbitrary initial-state composition.

MultiTargetSingletonPop generically decomposes actual public final-position
removal to dropCell and proves whole Option projection to Native.dropCell.
Selected task, cell, arena size/frontier and unrelated roots are arbitrary.
Exact global root delta includes frames, duplicates, canonical and peer roots;
source counted ownership gives cache=remainingroots+oneactualdebt. The staged
input is not a balanced/quiescent guest boundary. No ghost owner is added.

Generic coherent-source public entry now derives fresh count0→2, arena+1,
exact capsule/ticket, scalar coherence and maintained/actual strong-owner1.
Separate ORIGINAL source lastHolder rootocc1 and lastOwner actualpayloadcount1;
no post-entry counts are assumed. Outgoing cell is inside the old arena and
tombstoning preserves its length. Actual ticket/readonly now carry through registration and observation; the
original-source composition derives clear1, observeralive and full scalar
coherence with actual/cached owner1. PlainDrain totality now covers every occurrence, duplicates and independent
peer/other-target holds, preserving every retained STORED payload. Source
canonical bounds/disjointness and unchanged child counts through the body are
proved. Actual invocation release, total canonical drain and guest return now compose
from ORIGINAL owned public source through all default instructions. For EVERY
cell finalcount+canonicalocc+poppedocc=originalcount; fresh acquisitions and
releases cancel. Terminal scalar coherence, zero actual/cached target owners,
capnone/rowdead/argumentobserverexpired and retained stored payloads check.
Actual final roots now match final caches and COMPLETE both-target Ownership
is recovered from the original owned public source and actual supported
execution. The second target.s whole row and remaining task holdings are framed.
MultiTargetGuestControl now preserves history/frontier/publication/scheduler
and actual foreign invocation payload/readonly/request association at all five
actual phases from initially Valid control. Whole unrelated task/row framing
is separate from the protected actual scalar proof. MultiTargetGuestOwnership
now recovers full Ownership at every actual body prefix from original source
ownership. Prefix control requires no future drain witness (Drain is conditional
on phase=returned). MultiTargetGuestPeers now preserves full peerContinuations:
TWO-task guest availability excludes waiting-owner work, while an answered
foreign capsule/request remains parked and preserved. Do not generalize that
exclusion to larger pools. MultiTargetGuestGuards now preserves the complete
guardsAndCapsules predicate at every phase. Combined membership needs local
constructive Nat equality instances to avoid Classical.choice.
MultiTargetGuestDomain now covers BOTH canonical lists/shared children, real
payload provenance/final subheap, parent-role separation, captured contexts and
readonly/observer bounds. MultiTargetGuestValidity composes ALL Valid fields at
every actual phase and derives the whole supported public execution from
ORIGINAL Valid, actual removal, separate last-holder/last-owner facts and
inactive first guard/canonical. Source domain supplies plain children; no
endpoint validity or future helper success premise. Prefix theorem conditional
Drain applies only to returned. This closes the generic uninterrupted FIRST
target/GUEST return default path. Next target/return-site generalization and
actual async-operation preservation/totality, then native overlap.
MultiTargetSymmetry now exchanges logical target names/owner subtrees and
capsule/request/return tags, preserving physical handles/payloads/arena/holders.
Actual keyed owner operations and whole ReferentDispatch.release Options commute
including failures. Exact task roots/global multiplicities and full Ownership
survive; canonical enumeration reverses. Next actual fresh/begin and remaining
Valid symmetry, then transfer the first-target public proof rather than duplicate.
MultiTargetSymmetryEntry now proves entire config/state involution and whole
actual acquireValue/fresh/beginEpisode/dispatch/dropCell Option correspondence
including failures, for arbitrary targets/return sites. Physical destruction
events retain handles/order; request capabilities retain handle/ticket/task/PC.
Next public pop, callback execution/return and complete Valid symmetry, then
transfer the existing first-target guest proof rather than duplicate it.
MultiTargetSymmetryCallback now proves exact whole Option symmetry for public
pop, registration, argument-list/plain-canonical cleanup and completeReturn
for guest AND peer sites. Actual matchingWaitingRequest remains exact under
request tagswap; awaitingChild→afterPop uses the exact saved capability. Next
whole finish/tick and remaining Valid symmetry, then full guest transfer.
MultiTargetSymmetryFinish now proves whole actual finish AND tick Option
commutation on arbitrary states, including all failures, surviving owners,
retirement and both return sites. Proof-only retirementBranch is identified
with the existing finish expression, not a new runtime path. Next complete
Valid symmetry (active-row permutation, chronological history retained), then
transfer generic guest execution to either target without a duplicate stack.
MultiTargetSymmetryValidity now preserves ALL7 Valid fields under swap.
Active episode inventory uses Perm; chronological dispatch and ordered returned
records retain identity/task/order. Local constructive Nat equality keeps the
axiom audit within budget. Next original-state either-target actual public pop,
registration/three-tick trace and all phase Valid, using existing first-target
source theorem and state/config involution, not a duplicate proof stack.
MultiTargetDefaultGuest now derives ORIGINAL-state public pop/start/three-tick
trace and all5phase Valid for EITHER target via firstproof+symmetry/involution.
ObservedContinuation exposes actual running PC1 target/ticket/invocation/args,
registered/unpaused/selected and associated=true. Peer availability stays a
separate condition (foreign answered capsules are valid). Next CURRENT-state
Valid-preserving request/reply/idle-peer resume and PC-specific ticks, then
.peer source release and supported interleaving composition, then native overlap.
Close guest control before generalizing target/return-site or native overlap.
These helpers describe uninterrupted execution, not restoring old snapshots
after peer interleavings. Retained weak handles still observe undef when their target
retires; stored payload preservation is not visible-value preservation. Ticket freshness is a separate source control
invariant, not a consequence of storage ownership. Do not replace this lift with more finite fixtures.
Old FWF transfer alone does not establish the entire new two-target invariant.
Direct symbolic String parameters can make whole-machine rfl normalization
explode; use generic structural lemmas, or label finite integration honestly.
Use -DautoImplicit=false and explicit source `set_option autoImplicit false`
for direct probes; check complete lake builds before trusting the axiom report.

Then prove generic command invariant preservation/totality for the new runtime
and extend native overlap. Same-task nested callbacks, arbitrary guest code,
full source/provider integration, general strong graphs, resurrection/cycles,
cancellation/exception policy, atomic weak upgrade and general parallel teardown
remain separate gates. Cached owner counts justify rescue only with real count
exactness. A release helper rejecting detached strong payloads does not enforce
plain canonical contents: that domain is independent. Global root folds are
proofs only; no runtime census. Separate switch cost from append/history,
allocation, release, synchronization and validation costs.
