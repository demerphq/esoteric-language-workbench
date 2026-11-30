# Codex: ordinary Perl, async and local

The active project on `codex/perl-formal-semantics` is `formal/`, a readable
and Lean-checkable study of efficient async support for ordinary Perl's `local`.
Ruperl development remains paused. Do not edit the sibling ruperl repository.
This branch starts from workbench main; calculator/template history is reference
material. Do not install template hooks or model-tier approval stops.

Read `formal/docs/DESIGN-FRAMEWORK.md`, `formal/README.md`, `formal/docs/MODEL.md`, `formal/docs/STATUS.md` and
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

## Current checked framework

Latest strict checkpoint: 2394 named declarations, 621 build jobs, 69 live Perl
probes and 53 executable comparisons; complete axiom audit passes. The accepted
budget remains propext and Quot.sound. DESIGN-FRAMEWORK is the concise review
and implementation handoff, included near the front of the standalone HTML.
Read specialized chapters for exact hypotheses; old chronological next-work
statements in those chapters are historical, not the current task list.

MixedLifetime joins HASH/ARRAY frames, scalar identities, logical ownership and
callback roots. Earlier framed/structural/shared-view models retain narrower
provider and retirement bounds. Direct lexical hash element type changes,
nested alias edits, captured target/signed current-shape restoration, weak
values, deterministic release and topic/argument alias families have explicit
observations and admitted models. COVERAGE does not claim full Perl fidelity.

The CURRENT two-target/two-task kernel has ONE arena, maintained holder and
owner tables, full-generation handles, canonical/live/active rows and actual
task-owned control. MultiTargetInvariant.Valid has seven components: complete
Ownership, bidirectional guards/capsules, domain/role separation, bidirectional
peer links, selected runnable control, episode publication and bounded history.
Canonical children are plain. The tape is observe/clear/finish; same-task
nested callbacks, arbitrary guest bodies and general strong graphs are outside
this joined kernel. Allocation IDs do not reuse. Read ASYNC-FINALIZERS.

MultiTargetCurrentBody/Clear/Finish derive actual start and every PC tick
preservation/totality from CURRENT Valid. Clear admits extra scalar aliases.
Finish derives all three cases: surviving invocation scalar, expired invocation
with another strong payload owner, and total plain canonical retirement. Actual
PC0 establishes observer/invocation identity; raw Valid bounds alone do not.
Saved guest/peer return authority and ticket debt close internally; no consumed
prefix may suspend. No historical entry heap/frontier is restored.

MultiTargetRequest/Reply/Resume derive actual current control/storage safety;
reply resolves a current writable plain cell and all aliases see the write.
Public resume uses idle-peer preflight. Busy matching acknowledgment and obsolete
acknowledgment at the same ticket/PC are separate rejection obligations.

MultiTargetPeerPopValidity derives every successful PUBLIC peerPop Valid from
sourceValid and actualSome alone, recovering authority/position from actual
prepare. Source-admitted selected needsPop with a real removable position is
total across hole/nonfinal/plain-weak/surviving-strong/fresh-child cases.
Empty view rejects; hole succeeds. Fresh entry retains the exact old owner and
request, installs saved .peer return/awaitingChild, and publishes a fresh child
with two holders but one payload owner. Complete entry Valid derives from the
original source; canonical shared children and all-Nat counters are covered.
Fresh publication uses old bounded history and inventory Perm; chronological
dispatch/return order remains. Root inventories are proofs, not runtime scans.

MultiTargetAsyncProgram reuses EXISTING execute/run for start/tick/request/
peerPop/reply/guardedresume. Every successful finite supported program and
every successful prefix has full Valid, even if a later action fails. Guest
structural/select source integration remains separate. Source imports
CurrentCallback, not AsyncProgram, to keep this dependency graph acyclic.
Logical target symmetry and earlier singleton correspondence remain checked.

## Native evidence and review status

Retained-view Rust evidence uses Rc radix nodes and Arc COW strings: five tests,
54 selector configurations and 18 memory sweeps. It exposes private-tree
retention after restoration; descriptor selection is not scheduler throughput.
The old single-target rendezvous experiment remains a retained baseline.

The new std-only two_target_rendezvous.rs uses ONE Arc<Mutex<Vm>>, two target
rows and two REAL workers moving noncloneable heap-free authority. Five tests
pass edition2024 rustfmt and rustc1.99.1 -O -D warnings. A starts on worker0,
resumes on worker1 and resolves local-A/shared-first through its selected view
with ticket 0/PC 1/frontier 2. B returns through A's exact request; raw weak pop
changes no referent owners. Both locals restore while shared writes survive.
Two temporary mutants independently fail busy-peer and request-ID guards.
Guest pop preflights selection before mutation; COW test actually mutates bytes
with Arc::make_mut and checks exact peer bytes/unique second-allocation reuse.
Censuses/fingerprints are diagnostics only. No lock/borrow spans channel I/O.
Native evidence is independent, SERIALIZED publication, not Lean backend
refinement, fine-grained parallel collection, atomic weak upgrade or timing
proof. Evidence files record exact source digest, compiler and outputs.
Astra-high independently reviewed and accepted the revised native checkpoint.

STATUS: the scoped design-framework finish criterion is met and Astra-high
accepted the final handoff after concrete evidence/documentation corrections.
No proof or runtime milestone remains for this deliverable. Keep ruperl paused;
full production implementation is a separate phase. The completed framework is
an auditable model, composition laws, coverage, oracle evidence, parallel
protocol controls and justified cost/native evidence, not full-language or
production-backend implementation. Future extensions should start from an
explicitly scoped request rather than resurrecting historical next-work lists.

General strong graphs, private-view retirement, arbitrary guest DESTROY,
resurrection/cycles, complete source/provider refinements, cancellation/throw
cross-product, atomic weak upgrade, native counter overflow/generation reuse,
larger task pools, actor transfer/fork policy and scalable parallel teardown
remain explicit implementation gates in DESIGN-FRAMEWORK. Preserve honest
bounds and keep switching separate from admission, mutation, cleanup, integer,
history, instrumentation and synchronization work.
