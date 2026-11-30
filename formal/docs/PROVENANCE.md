# Evidence and verification boundary

This independent study starts at workbench `main`
`af8e3a35e199273d47252e1979bbada465e4922e` on branch
`codex/perl-formal-semantics`. It adapts the framework for Codex without moving
or modifying the paused ruperl implementation. The calculator and earlier
workbench documents are retained as reference, not used as Perl semantics.

The user selected ordinary pure Perl for this task. The canonical observations
come from the installed mainline `perl-5.44.0`, not XPerl. The initial exploratory
scalar probe was also run on XPerl before that clarification; it was rerun on
ordinary Perl, and no XPerl capture serves as the formal study's evidence.

Public installed POD for perlsub/perlfunc and the versioned public perltie and
perlvar manuals informed the scope audit. No Perl compiler/runtime source,
C headers, XS machinery or generated internal tables were read. Programs in
`probes/` are independently authored. The evidence JSON records the resolved
interpreter, SHA-256, version/configuration, each source SHA-256, separate
base64 stdout/stderr and exit status. Capture requires an explicit interpreter
and destination; check does not rewrite observations.

Lean source, proofs, cost recurrences and executable example projections are
independently authored. They begin at explicitly elaborated semantic commands
and canonical places; no source parser or full-Perl refinement theorem is
claimed. Examples are not generated from oracle outputs. The executable checks
compare independently generated model observations with recorded Perl bytes.
The exception comparison projects actual lookup, reference-register and phase
fields. The hash example assumes the separately specified point-edit and
cell-write elaboration; the array examples isolate selector/shape restoration.

Lean is pinned to `leanprover/lean4:v4.36.0`; the native checker reports commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. No Mathlib or downloaded proof
dependency is used. `Audit.lean` is generated from all named theorem declarations.
The actual `#print axioms` report is retained; the check accepts only standard
`propext` and `Quot.sound`, rejecting extra axioms and admitted-proof escapes.
These are kernel-checked proofs under Lean's usual foundational trust, not a
claim of an axiom-free foundation or an independently verified Lean kernel.

In the Codex filesystem sandbox, the elan launcher cannot update its home
settings. Checking therefore uses `make ... LAKE=/absolute/toolchain/bin/lake`
with the already installed native toolchain. Normal terminal use can run the
pinned project with `lake`; no project-specific network access is needed.

The RAM/path cost bounds are mathematical operation counts, not measured
latency, GC or actual native allocation totals. Canonical-place encoding,
provider behavior and inter-task sharing assumptions are listed separately in
MODEL/COVERAGE. Neither an unproved provider parameter nor a passing probe is
reported as a theorem about all programs using that feature.

Probe 128 uses independently authored pure-Perl tie methods. Its Lean comparison
begins with the outer cleanup stack prepared and elaborates the nested callback
bodies and their ordinary local declarations. The comparison observes output,
escaped scalar contents and final ordinary bindings; it is not a full tied
backend refinement. The shortened-array suspension perturbation is model-only.

The callback-pool continuation-only, stale-snapshot and current-content examples
are independently authored Lean constructions. They introduce no Perl async
oracle claim and do not change the 32 recorded Perl probes. Provider descriptors
and write footprints are explicit hypotheses; the closed first-order witness
instantiates them without enumerating opaque host-language closures.

Probes 129-130 compare deterministic destruction and weak-reference observations
with an independently written bounded direct-owner ledger. Their exception
cases explicitly elaborate cleanup followed by a caught marker. Probe 131 is
observation-only evidence about localization of a weak-valued scalar. The
installed Perl 5.44 perlobj/perlref POD documents supplied the public contracts;
no implementation source was read. No arbitrary DESTROY interpreter, object
allocation/refcount implementation or full async ownership proof is claimed.

Probes 131 and 135 now compare independently elaborated tagged weak-value
operations; 132-134 are observation-only topic/argument/saved-cell alias evidence.
The weak-registry path bounds concern its concrete radix algorithm, conditional
on encoding. Fresh generation selection and finding the last strong owner are
not inferred from those bounds. Public installed perlsub/perlsyn POD supplied
the argument/topic alias contracts; no interpreter internals were consulted.

Probe 134 now compares an explicit stable-cell execution that resolves its
write and saved read through a real captured register. Probe 136 separately
checks duplicate scalar aliases and an independent object-reference value copy,
including writes through one alias observed through the other. Final compared
states satisfy the generic cell holder/occupancy invariant. These are selected
nongraph elaborations with atomic destruction observations, not general source,
object allocation or task/callback lifetime proofs.

The shared scalar ownership examples are Lean-only async constructions. They
leave the 40 ordinary Perl probes and 28 sequential comparisons unchanged.
Destruction in the final releasing task's context is a proposed async policy;
sequential Perl does not prescribe it. The global owner-count theorem and peer
summaries are separate from cell topology and from native counter costs. A
negative control proves that omitted peer values can preserve topology while
retiring a still-owned referent.

The radix ownership counters and their capture/value release refinement are
independently authored Lean constructions. The generic finite-run theorem and
closed tests use the earlier CellPool model as reference semantics, not as a
runtime release subroutine. Both release orders and invalid-counter controls
are model-only. They add no Perl probes or sequential comparisons. Their cost
theorems count key-path operations, not measured native latency or memory use.

The incremental capture/copy refinement adds mixed acquisition/release
schedules and model-only weak-copy orderings before and after final release.
The examples resolve captured source cells and bootstrap before the tested
acquisitions. They preserve the same 40 observations and 28 sequential Perl
comparisons. No native weak-upgrade or interpreter implementation was studied.

The counter scope refinement now implements the full bounded scalar command
language against the earlier CellPool reference. Single-bootstrap model-only
fixtures exercise same-object writes, restored weak-cell destruction and
peer-retained temporaries, resolving actual current/captured locations. They
introduce no additional Perl probes or executable comparisons and make no claim
of general source elaboration, native timing or arbitrary destructor behavior.

The two-place element ownership join reuses AggregateViews radix entries and
HashScopes point restoration, linked at selected-cell identity by an explicit
key/base bridge. Its independently written Lean fixtures resolve actual view
and capture accesses. They include old alias edits, peer view separation,
actual weak-cell observation and release of a buried base cell after its last
logical holder disappears. These are model-only constructions; the 40 Perl
observations and 28 sequential comparisons are unchanged. Arrays and mixed
paths still have separate earlier provider evidence, not a joined ownership
proof. No interpreter implementation was read.

Probe 137 is independently authored pure Perl with visible DESTROY labels.
It compares negative tail-growth restoration, direct positive `[1]` restoration
after shift, and void removal of a temporary. The counter executor independently
elaborates these operations; output strings use actual selected shapes and
recorded destruction events. Capture/check retain source and executable hashes
and exact stream/status bytes. Earlier evidence is unchanged. The current
inventory has 41 live observations and 29 executable model comparisons.
Peer-array aliases and weak observations are Lean-only async constructions.
The bridges reuse public shape/selector contracts, not implementation code.

Probe 138 is independently written pure Perl using builtin::weaken and named
strong aliases retaining the admitted old/new containers. The mixed native
executor follows actual parent cells, captures the temporary before reading it
to seed the weak observer, and renders the current heap and destruction events.
The direct weak store is a selected copy/weaken elaboration while strong owners
remain, not a general builtin proof. Probe 139 has no permanent alias to its
old ARRAY and is observation-only evidence for the next lifetime boundary.
Both traces were independently reproduced during Astra review. Source hashes
and exact streams are recorded; the 43-observation inventory has 30 model
comparisons. Shared-task examples are Lean-only constructions, and typed
payload handles are admitted inputs rather than a modeled allocator. No
interpreter implementation was consulted.

Probe 147 is independently authored pure Perl using builtin::weaken. A helper
returns a scalar alias to avoid an extra lexical holder during final teardown.
The source tests independent array copying, localization through that copy,
reads through two parent-cell aliases and every release interval. The Lean
shared-parent executor independently renders selected-view reads and actual
event deltas. All 51 live observations and 39 executable comparisons pass.
Divergent async parent/task finalizer views are model policies without a Perl
async oracle. No interpreter implementation internals were consulted.

Probe 148 is independently authored pure Perl with builtin::weaken. Four cases
observe actual shared-parent overwrite, occupied undef, a frame retaining an
array across parent replacement, actual copied-value reinstallation and
two-alias same-cell assignment. All four were independently reproduced during
Astra review. The Lean renderer checks both alias registers for assignment and
uses actual payloads, view reads, liveness and every event interval. The live
inventory has 52 probes and 40 executable comparisons. Reinstallation's
unlocalized-donor rule is an async policy; ordinary Perl supplies no oracle
for selecting between divergent task-relative donor views. No interpreter
implementation internals were consulted.

Probe 149 is independently authored pure Perl; Astra reproduced the same
case before implementation. One retained lexical hash holds the original array;
an escaped entry-cell alias mutates the saved cell, and no independent strong
array copy conceals frame-only retention. The weak observer is seeded from the
actual parent value. The model renders both cleanup intervals and checks exact
ownership at the intermediate state, not merely the final text. All 53 live
probes and 41 comparisons pass. No interpreter implementation was consulted.

Probes 151-153 are independently authored ordinary-Perl programs, run against
the designated installed Perl 5.44.0. They exercise structural deletion/local
restoration, automatic DESTROY argument-cell lifetime/read-only behavior and
negative-selector retention after array clearing. They use builtin weaken and
public language behavior; no interpreter C/XS/header internals were inspected.
Their exact source/executable identities and stream/status bytes are captured
in the committed oracle evidence. These controls are not Lean comparisons.

Probes161-163 independently distinguish array mutation length visibility from
release ordering and object lifetime. They use one child, ordinary fillers,
holes, independent strong copies, builtin weak observers and normal/exceptional
scope exit. Only outer length is read inside the removal destructors. Probe162
reports weak survival at END while deliberately excluding global destruction
order. All67 source/executable identities and exact stream/status bytes are
recorded against installed mainline5.44. Astra independently confirmed the
physical-hole length boundary and the negative restoration thresholds. These
control162 remains oracle-only. Probe163 now has an independently rendered
Lean comparison from actual staged publication, real cleanup entry and later
clear. Its contract is length-specific, not arbitrary callback access to array
contents. No interpreter internals were consulted.

Probe161 now compares all24 cases to independent Lean rendering. Actual selected
scalar reads acquire the held reference, actual native copied-value removal
performs its release, and the callback-entry observer reports current context
length. Mutation, held release and later clear have separate sample intervals;
full validity derives from admitted initial heaps rather than endpoint fixtures.
Weak reads follow the actual selected lexical binding and stored weak handle.
Astra accepted the interval/ownership distinction and comparison. The inventory
has67 live observations and50 executable comparisons; no interpreter internals
were consulted.

Probe164 is an independently authored pure-Perl control of saved scalar versus
referent retention under negative restoration. All global scalar/reference
observer slots are explicitly weakened. A post-lexical-exit write through the
actual weak scalar alias triggers ordinary referent destruction while the
scalar stays live through END; normal and throwing paths agree. Astra had
independently reproduced this behavior. Source/executable hashes and exact
stream/status bytes are recorded among68 live probes. This new control remains
oracle-only; global-destruction ordering and interpreter internals are excluded.

Probe165 independently checks that a negative underflow does not block an older
positive restoration. Its scalar and object observers are explicitly weakened.
The Lean construction creates both frames through actual supported entry,
restores the old text by actual scalar read and derives all later validity from
the initial heap. The END comparison projects the final retained state; it does
not execute END blocks or model global destruction. Astra accepted the source
provenance, policy routing and comparison. All69 live probes and51 executable
comparisons pass. Probes162/164 remain oracle-only.

Probe164 now has an independently rendered Lean comparison. Actual retained
scalar lookup, undef publication and native outgoing-value dispatch produce
its observations; full validity follows from source entry and generic native
completion laws. Additional model checks cover the active ticket and a second
undef write, beyond the probe's printed observations. Normal/throw labels share
the modeled restoration tail; END is retained-state projection. The latest
strict run passes1871 declarations,454 build jobs,69 live probes and52 model
comparisons. Probe162 remains oracle-only. No interpreter internals were read.

Probe162 now compares its entire30-case matrix to actual Lean executions.
Shapes, filler identities, retained original scalar, post-clear event label and
weak outcomes are checked independently of the source observations. Input
exception labels share a restoration tail and END projects separate terminal
states. No general source exception/END interpreter or multi-target heap is
implied. Astra accepted this boundary. The strict checkpoint has1883 audited
declarations,457 build jobs,69 live mainline probes and53 model comparisons.

The async finalizer rendezvous is an independently designed execution policy,
not a Perl observation. Its actual source heap/local entries/release derive
from the existing admitted two-task model. Generic native boundary and point
write laws establish the capsule/request/reply/resume construction. There are
no new oracle records or outputs inferred from Lean. All1916 declarations pass
the strict axiom audit;467 build jobs,69 live probes and53 comparisons pass.
No native worker experiment is claimed by this proof checkpoint.

The native finalizer rendezvous is independently authored std-only Rust and
shares no interpreter implementation source. Its evidence records rustc1.99.1,
the exact source SHA256, three passing tests and actual two-worker output.
A separate expected-failure record comes from changing exact answered-request
matching to accepting any Answered at the same ticket/PC in a temporary copy.
The focused stale-ack test fails under that mutation. Astra independently ran
the corrected tests and checked the source digest. The experiment is not a
Lean backend refinement, native throughput result or general collector proof.
Explicit request/ack IDs and two-wait controls add checked Lean laws; strict
1926 declarations/469 jobs/69 probes/53 sequential comparisons pass unchanged.

ReferentDispatch uses existing independently authored HolderDetach/counter and
native dispatcher models as references. Exact singleton dispatch/drop adapter
commutation is proved for all inputs; the two-target shared arena/projection is
not yet implemented. Strict1934 declarations/473 jobs/69 probes/53 comparisons
pass with the unchanged two-worker Rust evidence. No Perl implementation
internals or new oracle records enter this increment.

The two-target entry prototype reuses independently authored scalar-detachment
and keyed release kernels. Its new proofs cover full-handle resolution, wrong
generation rejection, actual busy-task failure and incremental entry footprint.
There is no new oracle observation, native two-target implementation or complete
runtime refinement. Astra accepted the entry boundary with explicit whole-peer
operation/provenance obligations. Strict1941 declarations/477 jobs/69 live probes
and53 comparisons pass; the existing native worker evidence remains unchanged.

The peer-pop join reuses actual removeLast, queued scalar holdings, HolderDetach
and keyed referent release. Generic source/work matching, root multiplicity,
whole-operation failure preservation and new callback return-site provenance
are checked. No new Perl/native evidence or complete two-target trace follows.
Astra accepted this scope. Strict1949 declarations/481 jobs/69 live probes and
53 sequential comparisons pass with unchanged independent observations.

The new two-target default callback is independently authored over the shared
scalar/counter and target-row kernels. Its laws connect public finish to the
actual stored capsule and matched peer continuation, including slot consumption
and exactly-once stage advancement. Astra accepted the bounded protocol seam.
No new native/oracle evidence or full new ownership theorem is implied.
Strict1955 declarations/485 jobs/69 probes/53 comparisons pass.

The actual overlap and authentic late-child scheduler regression are authored
Lean executions, not Perl observations. The full strict run passes1984 named
declarations/499 jobs/69 live probes/53 unchanged sequential comparisons. The
23-state ledger is execution-specific; its root inventories are proof projections,
not operational ownership scans. No new native or async Perl evidence is claimed.

The first singleton representation bridge is authored model-to-model proof,
with no new Perl observations. Full strict validation passes1999 declarations,
503 build jobs,69 live probes and53 sequential comparisons. The weak-head
regression includes a low-level raw-detach event differential, whose retained
outer position is not a valid completed source state, and an actual public-pop
control that removes that holder and checks zero roots/absent scalar afterward.

The complete projected entry/dispatch/drop equations pass strict validation:
2003 declarations,505 build jobs,69 live probes,53 unchanged comparisons.
Astra-high accepted the equations and their idle-slot premise. No new oracle
observation or generic new-runtime preservation theorem is claimed.

Default clear opcode correspondence passes2007 declaration audits,507 build
jobs,69 live probes and53 comparisons. Astra-high accepted the bounded step.
Its single-argument/two-holder premise is explicit; entry must supply actual
invocation identity in the eventual end-to-end composition.

Both finish outcomes and the whole finish opcode pass strict2016 declaration
audits/509 jobs/69 live probes/53 comparisons. A failed preliminary strict run
caught a nil-case proof using a substituted-away variable; inferred witnesses
fix it, and the complete rerun passes. Direct Lean probes now also use
-DautoImplicit=false. Terminal metadata comes from the actual completed state,
not a caller-supplied endpoint. Invocation-scalar aliases above one holder
remain outside the admitted finish correspondence.

The finite public singleton integration and generic release-debt bridge pass
2035 declaration audits/517 build jobs/69 live probes/53 comparisons. No new
Perl observation is added. Three explicit payload configurations are used;
whole-state symbolic-string normalization exceeded practical checking costs.
The per-step correspondence equations retain their generic scope. Full framed
admission is proved for the actual projected entry, retained=[], and the generic
three-tick witnesses are identified with actual new execution. A later equation
also connects public pop through its staged debt to the reference dispatcher.

Generic coherent-source public entry passes2043 declaration audits/519 jobs/
69 live probes/53 comparisons. Astra-high accepted. Source root multiplicity
and source actual payload-owner count independently establish the two last
releases; fresh count and target liveness are derived. No new oracle evidence,
full control-history proof or generic successful-retirement claim is added.

Generic original-source entry/registration/observe/clear passes2050 declaration
audits/521 build jobs/69 live probes/53 comparisons. Astra-high accepted the
composition. Actual ticket/readonly capability and holder2→2→1 are derived;
full global-root/control-history preservation and retirement totality remain
separate. No new oracle observation is added.

Plain retirement totality and original canonical support pass2057 declaration
audits/525 build jobs/69 live probes/53 comparisons. Astra-high accepted. The
transfer uses only the old helper's scalar hypotheses, not full native admission.
Every occurrence is counted, and surviving stored payloads are preserved;
visible weak observations are not equated across referent retirement.

Generic actual pop/default callback/retirement/guest return passes2072 declaration
audits/527 build jobs/69 live probes/53 comparisons. Astra-high accepted. All-cell
counts derive from original ownership, actual releases and actual canonical
multiplicity; terminal metadata and retained stored payloads are read from the
completed state. Whole new Ownership and Valid predicates are not yet recombined.
No new oracle or native parallel evidence is added.

Actual-root matching and both-target final Ownership pass2079 declaration
audits/529 build jobs/69 live probes/53 comparisons. Astra-high reviewed the
storage closure; the subsequent complete strict run passes. This recovers the
whole storage predicate for the admitted public execution, not the remaining
control/domain/scheduler Valid fields or arbitrary async schedules.

Guest-phase control preservation passes2091 declaration audits/531 build jobs/
69 live probes/53 comparisons. All five actual phases preserve history,
publication and scheduler from initially Valid control, and protect the actual
foreign strong readonly argument and request/control association. Intermediate
whole ownership and remaining Valid fields are not inferred. No new oracle or
native parallel evidence is added.

Actual body-prefix whole ownership passes2097 declaration audits/533 build
jobs/69 live probes/53 comparisons. Prefix control hypotheses now require the
actual drain only for the returned phase. All-handle payload totals and exact
owning-root deltas recover the complete storage predicate from original source
ownership. Remaining Valid fields and arbitrary interleavings remain open.

Guest peer-continuation closure passes2105 declaration audits/535 build jobs/
69 live probes/53 comparisons. Astra-high accepted. Guest availability excludes
waiting owners specifically for the two-task scheduler; answered foreign
requests remain pending and preserved. No new oracle/native evidence is added.

Complete guest guard/capsule closure passes2113 declaration audits/537 build
jobs/69 live probes/53 comparisons. The first audit rejected Classical.choice
in the combined membership proof; local constructive Nat equality instances
remove it, and the subsequent complete strict run passes the unchanged axiom
budget. Domain and full Valid composition remain open.

Complete domain and source-composed whole Valid pass2127 declaration audits/
541 build jobs/69 live probes/53 comparisons. All actual default guest phases
derive from original Valid and actual supported source removal; no endpoint
certificate or future helper success is admitted. Both canonical lists and
shared children are covered, while nonowning observers require allocated IDs
only. This is the uninterrupted first-target/guest path; async operation and
general parallel preservation remain separate. No new oracle/native evidence.

Logical target storage/dispatch symmetry passes2145 declaration audits/543
build jobs/69 live probes/53 comparisons. Whole keyed release/dispatch Options
commute, including failures, while physical handles and scalar payloads stay
fixed. Complete Ownership and root multiplicities are preserved; full public
execution/Valid transfer remains open. No new oracle/native evidence is added.

Whole-state involution and actual acquisition/allocation/entry/dispatch/drop
symmetry pass2158 declaration audits/545 build jobs/69 live probes/53
comparisons. Astra-high accepted. Whole Option correspondence includes failures
and physical destruction-event order, for arbitrary target and return-site.
Public pop/callback/whole Valid transfer remain separate next steps.

Public pop, registration, argument/canonical cleanup, actual waiting-request
matching and complete guest/peer return symmetry pass2170 declaration audits/
547 build jobs/69 live probes/53 comparisons. Astra-high accepted. Full Option
equations preserve failures and exact awaitingChild→afterPop capability checks.
Whole finish/tick and remaining Valid symmetry remain open.

Whole actual finish/tick symmetry passes2173 declaration audits/549 build jobs/
69 live probes/53 comparisons. Astra-high accepted. All failed Options and
owner-survival/retirement/guest-return/peer-return branches are included on
arbitrary source states. Complete Valid symmetry remains before public transfer.

Complete target-swap Valid preservation passes2187 declaration audits/551 build
jobs/69 live probes/53 comparisons. Astra-high accepted. All seven fields are
preserved; active-row inventory uses permutation while dispatch and return
chronology stay fixed. Public either-target trace transfer is next.

Either-target original-state public execution and its observed request
capability pass2191 declaration audits/553 build jobs/69 live probes/53
comparisons. Astra-high accepted the2190 trace and requested the additional
observed capsule fact; the strengthened result passes the subsequent complete
strict run. Peer availability is separate. No new oracle/native evidence.

Current-state control framing and complete guarded-resume Valid preservation
pass2200 declaration audits/557 build jobs/69 live probes/53 comparisons.
Astra-high accepted. The result uses the actual idle-peer preflight and current
matched answered capsule, not an old entry heap or frontier. Request storage
framing is included; full request/reply control preservation remains separate.

Actual requestPeer complete current-state Valid preservation and conditional
totality pass2210 declaration audits/559 build jobs/69 live probes/53
comparisons. Astra-high accepted. Waiting owner and matching selected peer work
publish together; request counter advances once without heap/ticket-frontier
change. Reply's intentional aliased scalar write remains separate next work.

Actual plain write and complete current-state reply preservation/conditional
totality pass2229 declaration audits/563 build jobs/69 live probes/53
comparisons. Astra-high accepted. The exact current-view cell and all resolving
task views see text; unrelated payloads and all holder/strong-owner counts stay.
Mismatched requests publish no write/ack. The write is the actual forward stage
before acknowledgment, not restoration of an old snapshot. No new oracle/native
evidence is added. Current callbacks must next admit extra scalar aliases.

Current registration/observation validity/totality, explicit observed invocation
identity, repeated current-PC1 request totality and actual alias-aware clear
prefix pass2251 declaration audits/569 build jobs/69 live probes/53 comparisons.
Astra-high accepted the2245 body and requested explicit observed identity;
the strengthened body and derived clear count prefix pass the subsequent run.
Full clear Valid and current finish alias branches remain open. No new oracle
or native parallel evidence is added.

Current clear complete Valid preservation/totality with extra aliases passes
2259 declaration audits/569 build jobs/69 live probes/53 comparisons.
Astra-high accepted. Actual global/parent-root removal matches maintained
counter decrement, retaining invocation and extra aliases. Observer liveness
explicitly requires actual invocation identity. No new oracle/native evidence.

Current PC2 admission, three exhaustive ownership cases and consumed-prefix
return seams pass 2278 declaration audits/573 build jobs/69 live probes/53
comparisons. Actual return is total from saved authority and repays one guard
removal ticket debt; roots protect foreign strong readonly arguments. These
conditional internal seams do not yet establish public finish preservation or
derive per-branch prefix ownership. No new oracle/native evidence is added.

Shared consumed finish closure passes 2292 declaration audits/575 build jobs/
69 live probes/53 comparisons. Actual completeReturn success and full Valid
are derived from source Valid/Ready and branch-provided footprint/ownership.
Canonical payload retention uses actual owning roots, not membership alone.
The actual public finish storage paths are not yet connected. No new oracle
or native evidence is added.

Actual surviving-invocation-alias finish passes 2297 declaration audits/577
build jobs/69 live probes/53 comparisons. Original Valid/Ready and at least two
actual scalar holders derive the entire public path, internal footprint and
Ownership, actual return and full Valid. Astra-high accepted. Stored observer
ID preservation does not itself identify its referent. No new oracle/native
evidence is added.

Actual final invocation detachment and rescued-target public finish pass 2306
declaration audits/581 build jobs/69 live probes/53 comparisons. Internal
released Ownership is derived from real root, scalar and target-owner deltas.
The second public path derives actual finish/return and complete Valid with
expired scalar but live target. No new oracle/native evidence is added.

Zero-owner retirement and exhaustive current finish pass 2320 declaration
audits/585 build jobs/69 live probes/53 comparisons. Generic running callback
steps pass the subsequent 2323 audits/587 jobs run. The existing interrupted
callback/rendezvous runner and successful-prefix safety pass 2326 audits/589
jobs/69 live probes/53 comparisons. Astra-high accepted each checkpoint.
PeerPop entry and guest structural actions remain outside the generic schedule
fold. No new oracle/native evidence is added.

Actual needsPop source authority, preparation, all-cell dequeue debt and public
release decomposition pass 2333 declaration audits/591 build jobs/69 live
probes/53 comparisons. Astra-high accepted. The internal prepared/dequeued
states are not suspension boundaries. Public post-pop Valid, no-child and child
entry remain separate next obligations. No new oracle/native evidence is added.

Waiting-target no-child execution and distinct-target inactive guard pass 2340
declaration audits/593 build jobs. Shared no-child validity closure and protected
capsules pass 2347 audits/597 jobs after replacing a library Nat equality path
that pulled in Classical.choice with local constructive instances. Accepted
axioms are unchanged. Actual aliased scalar and hole public-pop validity plus
general optional-holder debt pass 2356 audits/601 jobs/69 live probes/53
comparisons. Astra-high accepted. No new oracle/native evidence is added.

Final scalar surviving-target pop and full same-waiting-target validity pass
2361 declaration audits/605 build jobs/69 live probes/53 comparisons. Final
plain/raw-weak scalar release passes 2367 audits/607 jobs/69 probes/53
comparisons. Astra-high accepted. Raw weak release does not use value-copy or
upgrade semantics. Genuine distinct-target child entry remains open. No new
oracle/native evidence is added.

Actual distinct-target peer child entry and generic fresh-entry Ownership pass
2375 declaration audits/611 build jobs/69 live probes/53 comparisons. Astra-high
accepted. Exact old owner/request and saved peer-return site are retained, with
two holders but one payload owner at the original arena frontier. Full entry
Valid remains open. No new oracle/native evidence is added.

Fresh-entry capsule/guard protection passes 2380 declaration audits/613 build
jobs. Episode publication, bounded history, peer links and scheduler pass
2384 audits/615 jobs. Complete fresh child domain/entry Valid passes 2390
audits/619 jobs. Exhaustive public peer-pop validity, empty-view rejection and
existing interrupted-runner peerPop composition pass 2394 audits/621 jobs/
69 live probes/53 comparisons. Earlier accepted axiom budget remains unchanged.
No new oracle/native evidence is added at this checkpoint.

The independent two-target native experiment passes rustfmt edition2024 and
rustc1.99.1 -O -D warnings in normal and five-test builds. Source SHA256 is
1e4caa573592d727cc94390725c2c37a86234923487e719de64f039e9f761769.
The recorded run migrates A from ThreadId2 to ThreadId3, reaches two active
guards/frontier2 and reports worker-resolved local-A/shared-first/ticket0/PC1.
Matching-busy and obsolete-answer guard mutants each fail their focused test
with exit101. Astra-high independently checked the revised source, five tests,
formatting and digest and accepted publication. Native evidence is independent
of the Lean model, not a backend refinement or general parallel weak-upgrade
proof. Lean/oracle checkpoint remains2394 audits/621 jobs/69 probes/53 comparisons.

The final design-framework review is accepted by Astra-high against WORKPLAN's
scoped finish criterion. DESIGN-FRAMEWORK consolidates the architecture, exact
bounded proof scope, independent native evidence, cost model and implementation
gates. Final corrections distinguish oracle-only153 from compared151/152 and
bounded162/164/165, replace obsolete README async-preservation claims, expose
tied/external-environment provider policy, and use a checkout-relative HTML open
command. The standalone review regenerates successfully. No further proof or
runtime milestone is required for this deliverable; ruperl remains paused.
