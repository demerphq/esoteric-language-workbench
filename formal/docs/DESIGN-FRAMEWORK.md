# Design framework and implementation handoff

The study supports a concrete architecture for async-friendly Perl `local`:
retain each continuation's binding/shape views and restoration obligations,
while keeping scalar identities, referent lifetime and shared mutations in one
current runtime. Switching need not reinstall every localized place into a
singleton global namespace. Nested aggregate elements, aliases and deterministic
cleanup are part of the design; a task-local package stash alone is insufficient.

A user-visible tied STORE or an external process-environment observer cannot
be made task-isolated merely by choosing a continuation view. Define explicit
provider-specific virtualization or sharing, and never replay its callbacks on
switch. The checked view architecture is not a universal external-effects policy.

This is an auditable design framework with checked bounded constructions. It is
not a proof that every ordinary Perl provider, arbitrary guest callback or native
parallel collector has been implemented. Ruperl remains paused. The study targets
ordinary pure Perl 5.44.0 and independently authored programs; interpreter
implementation code and C/XS internals are outside its evidence.

## What the language model retains

| Identity or state | Meaning and operational consequence |
|---|---|
| Aggregate identity plus selector | Resolve the final localized place once; rebinding an ancestor must not retarget cleanup |
| Task's binding/shape view | Retain the admitted view across suspension; ordinary structural edits and isolated bindings have explicit visibility rules |
| Scalar cell identity | Aliases share a logical scalar; mutation through that identity remains observable after a binding restores |
| Stored value and referent owner | An occupied scalar owns its strong payload once, even with several scalar holders; independent copied strong values own separately |
| Physical COW backing | Immutable bytes/nodes may be shared without merging Perl scalar identity or adding logical object owners |
| Restoration frame | Own the saved holder and captured target/selector; restore the saved binding before releasing the actual displaced current holder |
| Callback capsule and caller boundary | Keep invocation roots, arguments, ticket, PC, return authority and dynamic cleanup order across waits |
| Weak observer | Retain nonowning identity; consult current generation/liveness, including the active finalizer guard |

The user's motivating lexical hash case is covered directly by oracle119 and
its elaborated model: a lexical hash element that originally holds an array
reference can be localized to a hash reference and restored. Oracle120 extends
this with nested same-place scopes, deletion/reinsertion and alias mutations.
The saved identity and unrelated edits survive; restoring a complete old heap
would give the wrong result. Array models additionally retain the captured array
and signed selector and use current shape at restoration. Topic, argument and
other alias families have their own explicit coverage in ALIASES and COVERAGE.

## Runtime and execution contract

A candidate VM has a shared scalar arena, stable aggregate identities,
maintained scalar-holder and strong-referent counters, generation/liveness rows,
and task-owned view descriptors, VM control and restoration stacks. Persistent
radix views share unaffected paths. The operational release path updates keyed
counters; whole-root inventories are proof predicates and diagnostic checks,
not an instruction to scan every task on mutation or switching.

A candidate core representation gives hashes and arrays an independent
contextual-view flag: ordinary storage takes a direct path, while a flagged
aggregate selects the admitted task's view. Existing magic/tie metadata remains
separate. This avoids making task views another tie class; provider effects still
need their own contracts. Promotion must preserve existing element-cell identities
so captured scalar references remain valid. The flag fast path and promotion/demotion policy have
not been implemented or benchmarked, and even the direct path may pay a check.

Local entry moves the old binding holder into a frame. Assignment acquires new
ownership before releasing the actual old value. Scope exit restores the saved
binding before releasing the value displaced at that moment; it need not be the
original temporary. A continuation resumes on the CURRENT heap and frontier.
Suspension preserves live roots, not an entry-time heap snapshot. Callback
completion consumes the actual current ticket/slot once and returns to its saved
caller. Restoration, callbacks and exceptions need one authoritative dynamic
order, even when cleanup itself suspends or fails.

Deterministic destruction and weak references constrain the VM's observable
lifetime contract, not the choice of C-compatible refcount APIs. The checked
model distinguishes held scalar, occupied payload, referent owner, active
finalizer guard, weak identity and physical backing. During an admitted
finalizer a zero-owner guarded referent remains weakly live; retirement clears
it at the correct boundary. Host Arc::Weak by itself is not that contract.

Three finish outcomes are derived from current roots and counters:

1. Another holder retains the invocation scalar and its strong payload.
2. Invocation expires, but a different occupied strong scalar retains the target.
3. Both end, so actual canonical cleanup retires the target.

The third path handles duplicate and shared plain child IDs by occurrence
multiplicity. A child still held by the other target survives. Bound durable
observer IDs are not assumed to identify invocation: actual PC0 observation
establishes that identity for later liveness/expiration statements.

## Checked async kernel

The current composed kernel has TWO targets, TWO task slots and ONE arena.
It supports default observe/clear/finish callbacks, readonly invocation scalars,
plain canonical children, actual peer pops and intentional shared plain writes.
The seven Valid components are exact scalar/referent ownership, bidirectional
guard/capsule association, domain/role admission, bidirectional peer links,
selected runnable control, unique episode publication and bounded dispatch
history. Symbols naming released scalars remain allocated tombstone IDs.

Every stored running callback has a successful valid tick in this admitted
kernel. Request parks the real owner and publishes matching peer work. Public
peerPop recovers its source authority and actual removed position; all hole,
aliased scalar, final plain/weak, surviving strong owner and new-child cases
preserve full Valid. An empty view rejects; an existing final hole succeeds.
The genuine last-owner case installs B with the saved .peer request site while
A remains parked with its original strong readonly argument and ticket.

The EXISTING action runner composes start, tick, request, peerPop, reply and
public guarded resume. Every successful finite supported schedule and every
successful prefix preserves all seven components. An unsuccessful suffix does
not invalidate an already successful prefix. Actual control and storage are
threaded forward; callers do not provide classified ownership cases or final
validity. This is a safety result, not a termination claim for arbitrary parked
schedules or guest programs. Internal queue/guard-removal prefixes cannot yield.

Two guards have independent obligations. A matching answer cannot resume its
owner while the peer owns a new runnable callback. An obsolete answer at the
same target/ticket/PC cannot resume a later request that has already been
answered. Fresh ticket numbers alone do not establish either property.

## Evidence and reproducible review

| Evidence | Verified scope |
|---|---|
| Lean 4.36.0 | 2,394 named declarations; strict 621-job build and complete axiom audit accepting only propext/Quot.sound |
| Ordinary Perl 5.44.0 | 69 source/executable-integrity-checked live probes; 53 elaborated executable comparisons |
| Persistent-view Rust experiment | Five tests, 54 selector configurations and 18 retained-memory sweeps; selection versus mutation/reclamation costs separated |
| Single-target native rendezvous | Retained baseline with two waits, worker migration and request-ID negative control |
| Two-target native rendezvous | Five tests: overlapping guards, exact peer return, worker-resolved private/shared reads, matching-busy and obsolete-answer rejection, selected guest-pop preflight, actual COW byte mutation |
| Two independent native mutants | Removing either busy-peer or request-identity guard fails its focused regression |

The two-target native run transports a move-only heap-free authority token
between real workers over ONE Arc<Mutex<Vm>>. A starts on ThreadId(2) and resumes
on ThreadId(3), resolving local-A/shared-first through its selected view with
ticket 0/PC 1/frontier 2. Publications are serialized, and no lock or VM borrow
spans a channel handoff. The diagnostic root census is outside operational
counter updates. This is independent native evidence, not a proved Lean backend
refinement or a fine-grained concurrent collector. Exact commands, compiler,
source digests and outputs are in ASYNC-FINALIZERS and the evidence files.

Build the standalone offline HTML review from the repository root:

```sh
make formal-review
xdg-open build/perl-local-async.html
```

## Performance obligations kept separate

| Operation | Supported conclusion / engineering obligation |
|---|---|
| Switch retained task descriptors | Constant selector work in the stated handle/RAM model; no changed-binding replay |
| Lookup/update a radix view or ownership counter | Key-path bounds; encoding width, integer work, allocator and atomics are additional costs |
| Task admission / new object view | Requires authorized live roots and explicit visibility policy; not free because switching is cheap |
| Ordinary long-string assignment | Shared COW backing can avoid payload copying; mutation may detach it |
| Restore one place | Change the captured binding against current shape/state and release actual displaced ownership |
| Final release / unwind | Work follows actual released holders, frames, children and effects; linear teardown is not charged to switching |
| Retained memory | Restored equal bindings can retain private node trees; path sharing need not return automatically |
| Parallel publication | Native mutex evidence supplies serialized transitions; scalable locking/atomics and weak upgrade need refinement |
| History / instrumentation | Specification list appends, root folds and diagnostic snapshots do not imply constant-time production operations |

The naive alternative has a checked lower bound: installing N different
continuation bindings into singleton slots needs at least N corresponding
writes. Retained views avoid that work at every switch. They do not make task
creation, graph reclamation or destructor execution constant time. No native
throughput or unqualified whole-operation O(1) claim is made here.

## Threads, actors and implementation gates

The separation of task identity from worker identity supports parallel worker
pools and movable continuations. Immutable backing may be shared; mutable data
needs explicit ownership transfer or synchronized shared-cell access. Logical
alias/ownership accounting must survive either. These are useful foundations
for Elixir-style messaging; legacy Perl ithread cloning is not a requirement.
Fork inheritance, mailbox ownership, abandoned generators and external resource
semantics are separate policies, not automatic consequences of a cheap selector.

An implementation can now prototype the retained-view/shared-cell design
against explicit laws and counterexamples. Before claiming general Perl fidelity
or native parallel safety, it must discharge these existing gates:

- Join arbitrary strong aggregate graphs, parent/private-view retirement,
  resurrection/cycles and general guest destructor code beyond the bounded tapes.
- Refine every admitted source/provider and alias family, including lvalue/RHS
  ordering, globs/magic/ties, sparse/negative array corners and source parsing.
  Unsupported model results remain distinct from Perl exceptions.
- Refine the proposed task/object structural-view policy and its admission /
  retirement rules; settle spawn/fork/messaging and generator-abandonment policy.
- Specify async exception/cancellation delivery and compose it with general
  effectful providers and retained callback roots. Earlier bounded exception
  models do not prove that entire cross-product.
- Implement and justify native publication, atomic weak upgrade, counter overflow,
  generation reuse, scalable ownership and backing-memory reclamation. The
  serial atomic-step proofs are the specification for that refinement.

These gates bound the deliverable. They do not require reinstalling all local
state at context switches. Ruperl implementation remains a separately authorized
phase; no production compiler or existing XS ABI compatibility is delivered here.
