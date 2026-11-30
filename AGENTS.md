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

Latest strict checkpoint: 1871 named theorems, 454 build jobs, 69 live Perl
probes, 52 executable model comparisons. Astra accepted guest publication and
program composition. See STATUS/WORKPLAN for current verification and gates.

SV1 now checks two admitted A views over one current shared runtime. Actual
peer writes reach saved cells, moved temporaries survive, and the real last
release enters a task-1 callback before retiring its stored weak identities.
Sixteen concrete checkpoints have exact ownership. Generic context framing,
switching and text allocation/plain write laws are separate from these concrete
certificates. No implicit view admission or default language policy follows.
Focused cleanup now lifts over generic task count and fixed actual peer-root
occurrences, retaining empty-prefix defaults. Root lists may overlap. Native
roots already include all native tasks; ambient roots contain only other outer
structural contexts. Actual footprint preserves selected task, monotone arena
and reduced child roles. Protected drain recomposes full ReadyPool, exact global
ownership and unchanged peer contexts. Peer reads may change through shared
payload/registry updates. Two initial-heap controls derive endpoints generically:
same scalar peer prevents detachment; independent strong peer prevents finality.
SV1 guest publication and quiescent switches now preserve full ReadyPool.
Finite dynamically admitted guest/select programs have total protected cleanup;
the ten-action original SV1 witness derives its endpoint from only initial
ReadyPool. Admission checks publication support, not finish or endpoint facts.
Plain-write storage lemmas do not bypass real loaded-slot/readonly guards.
ReadyPool is a storage/phase boundary and does not assert every object=cfg.outer.
Probes161-163 now sharpen153/159: prefix length commits before the final
physical removed position (even if a hole), while clear callbacks see old
length; independent strong copies delay D until ordinary new length is visible.
Negative restoration below saved-distance threshold retains referent through
END in both normal/exceptional exit; do not invent a hidden frame or silently
approve a departure. StructuralArrayLengthStaging now derives nonowning markers
from physical positions and samples actual callback entry on the existing
execution. Generic characterization distinguishes trailing holes/repeated IDs;
step/driver projection and total staged finish reuse existing full Valid.
Marker-count alignment alone is not arbitrary-plan length fidelity. The
contract is for published plans/reachable transitions. Callback ticks/return
and pause/resume preserve length metadata; only successful staged finish
commits ordinary final length, not raw quiescence. Sparse163 compares actual
rendered output, with subsequent clear validity derived from the first cleanup.
Independent strong copyAt now loads actual selected scalar/payload, acquires
native value owner and preserves framed ownership/full Ready. Native copied
value removal has generic actual-dispatch ownership preservation, including
nonfinal decrement and real last-owner begin. Ownership debt is transient, not
a balanced Ready or extra scalar root. Full actual copy-drop now establishes
Valid plus fresh entry and unchanged context; successful publication has total
default finishDrop (4 callback steps plus 2 quiet idle units). No empty/foreign
register droppability claim. CompletedCopyRelease requires staged completion and
actual quiescence, runs native drop once and samples actual callback context
length, with separate interval samples and intact native event history. Probe161
now compares24cases, deriving mutation/helddrop/laterclear endpoints generically.
Weak observers in161/163 resolve actual selected lexical binding; do not hardcode
fixture cell0. Next implement bounded opt-in observed544 negative-retention
provider before multi-object159 widening (Astra plan accepted). Probe164 confirms
saved writable scalar and referent survive lexical exit; a post-exit undef write
destroys referent while scalar stays live through END. Carrier holds real saved
Loc occurrences outside optional A access context, not copied values or ghosts.
Move only head frame's saved Loc; preserve duplicates, shape/payload/counters/
registry/events and let older frames unwind. Scope: originally admitted existing
fromEnd selector, distance>0 and currentLength<distance. Keep unsupported policy
separate; no default language decision, inferred interpreter mechanism or
promised post-END release/order. Carrier memory can grow. Forgetting empty outer
access context is not A lifetime proof. Carrier transfer/full Valid, successful
leave→totalcleanup and external observer bounds now check. executeAndDrain takes
Policy and routes EVERY .leave through leaveAndDrain, including older scopes.
Nonexit transport takes publication support plus arena-monotonicity footprint,
not endpoint Valid. Probe165 compares actual nested positive/negative entries,
inner underflow, older actual saved-cell restoration and post-access retention;
all endpoints derive from initial heap. current/bodyPublication getters are
proof helpers with explicit outerSome premise, not fallback-view admission.
END is retained-state projection, not END interpreter/global teardown. Next
compose162 thresholds;164 post-exit scalar writes now check below. FramedDefaultCallback now
provides native FWF arbitrary-retained-root preservation/footprint and total
three actual ticks from fresh unpaused PC0/nonemptyarg/defaultcode/noPrivate.
StructuralCallbackPhase/default footprints/cleanup progress delegate to core;
fresh structural helper supplies its own fourth handoff. No VM algorithm or
arbitrary-code/paused-cursor termination claim changed. Use native core after
outer=None; do not fabricate A. Observer is lookup authority, not owner. Publish
undef into actual writable observed cell BEFORE dispatching old payload debt;
keep carrier counts unchanged. Check same scalar nowundef while actualticket
active/objectweaklive, then scalarweaklive/objectweakdead exactlyonce after
finish. No independent copied value should rescue the old payload. Preserve
guarded readonly/plain-child domains. No-write retains1/1 throughEND.
General callback
element access remains open. No stale owning A view, fake hole
holders or duplicate-ID position inference. Object-A association lifetime and
parallel publication remain separate.
Structural State/Execution operations now accept a runtime task count with
default one; full readiness/drain proofs now accept generic size and ambient roots.
SV1 uses real Runtime 2 ticket/caller identity. Switch only at guest-quiescent
cuts (empty current release queue, no active callback); saved locals may remain.
The single active ticket/argument record does not yet support peer execution
during a suspended finalizer. Do not claim that protocol from the size refactor.

RetainedScalarWrite now executes actual weak-observer lookup and writable-cell
undef publication before dispatching the actual old payload debt. Shell retains
only real carrier roots and observer, never an outer A or runtime snapshot.
Full native entry/total default completion and carrier/observer preservation
are generic. Probe164 compares four cases; expanded checks prove same cell
undef with active ticket/objectweaklive, then scalarweaklive/objectweakdead,
exactly one event, and second-write full validity/no redispatch. Examples use
irreducible snapshots for elaboration performance, not a proof escape. Normal/
throw fixtures share the restoration tail; END projects retained state.
Next compose162's distance/length thresholds before widening multi-object159.
