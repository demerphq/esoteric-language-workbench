::: {.executive-page}
# Perl with efficient async `local`

**Executive summary — reviewed design framework**

**Conclusion.** Perl's `local` is not inherently incompatible with asynchronous
execution. The study establishes a concrete design and checked implementations
for important cases, including nested aggregate elements, aliases, deterministic
destruction and overlapping finalizers. It provides a foundation for a new Perl
core; it does not yet prove complete language compatibility or scalable native
parallel memory safety.

## The central design choice

Keep each task's binding and container views, cleanup frames and execution
position across suspension. Keep scalar identities, object lifetimes and shared
mutations in the current shared runtime. Switching selects the retained task
context instead of reinstalling all its localized bindings into global slots.

This separates **which binding a task sees** from **which scalar an alias
identifies**. A localized hash element can temporarily change from an array
reference to a hash reference, then restore its saved binding. Changes made
through an alias to the original scalar remain visible. Array restoration also
retains the actual container and saved selector and respects current shape.
A private package namespace alone cannot provide these semantics.

Persistent views share unchanged structure. Immutable string backing can also
be shared until mutation. This avoids wholesale heap copying on suspension and
ordinary string assignment, while preserving separate logical scalar identities.

## Lifetime and cleanup are part of execution

The model explicitly distinguishes scalar holders, strong references to objects,
weak observers and physical shared backing. Multiple aliases to one scalar do
not create multiple copies of its stored object reference. Independent copied
strong values do create additional owners.

Cleanup restores the saved binding before releasing the actual value displaced
at scope exit. A suspended destructor retains its arguments, execution position
and return authority. It resumes against the current heap, preserving changes
made by its peer. Active finalizer guards prevent duplicate automatic dispatch
and keep weak-reference lifetime consistent with admitted destruction semantics.

## What this enables

The architecture supports movable continuations and worker-pool scheduling
without requiring legacy Perl thread cloning. It provides foundations for
Elixir-style messaging, provided mutable ownership transfer and synchronized
sharing receive explicit contracts. Fork inheritance and external resources
remain separate policy decisions.
:::

::: {.executive-page}
# Evidence, limits and implementation direction

## What has been checked

- **Formal verification:** 2,394 audited Lean declarations; all accepted proofs
  use only the stated standard axiom budget. The strict build passes.
- **Language observations:** 69 independently run ordinary Perl 5.44.0 probes,
  with 53 executable model comparisons. The study uses public contracts and
  authored programs, without studying interpreter C or XS internals.
- **Composed async execution:** in the bounded two-task, two-target kernel,
  successful callback, request, peer-pop, reply and resume operations preserve
  all seven ownership, control and publication invariants. Every successful
  prefix of the supported schedules preserves them too.
- **Native evidence:** five Rust tests exercise two real workers sharing one
  current VM. The suspended owner A retains its local binding and callback ticket while
  the peer's finalizer B enters and finishes; A then resumes on another worker and reads the peer's
  shared update through its own selected view.

Two deliberate guard mutations fail for different reasons: a matching acknowledgment
must not resume A while B still owns runnable execution; an obsolete acknowledgment must
not satisfy a later request at the same callback ticket and instruction position.
The tests also check actual copy-on-write byte mutation and rejection before
an invalid guest pop changes selection or a view.

## Performance conclusion

Retained context selection has constant selector work in the stated model;
it does not require scanning every differing localized binding. Reinstalling N differing bindings instead requires at least N corresponding
writes; no matching upper bound is claimed.

This does **not** make every operation constant time. View updates have key-path
costs; task admission, allocation, cleanup and reclamation have their own work.
Equal restored bindings can still retain private backing trees. The native
experiment serializes VM transitions with a mutex: it demonstrates migration
and overlapping lifetimes, not throughput or fine-grained parallel collection.

## Remaining implementation gates

1. **Complete language coverage:** refine remaining providers and alias cases,
   source evaluation and parsing, magic/ties, and difficult array behavior.
   Visible tied callbacks and external environment observers need explicit
   virtualization or sharing; switching must never replay their side effects.
2. **General lifetime behavior:** extend beyond restricted callback bodies and
   child graphs to arbitrary destructors, strong aggregate graphs, resurrection,
   cycles and the full interaction of exceptions and async cancellation.
3. **Production concurrency:** refine native synchronization, atomic weak upgrade,
   generation reuse, counter limits and scalable reclamation; specify actor
   transfer, spawn/fork inheritance and abandoned generators.

**Recommended next phase.** Use this framework as the specification for a bounded
Rust prototype when ruperl development resumes. Build task views, ownership and
resumable VM control together, and expand compatibility against the recorded
observations. The design-framework phase is complete and Astra-reviewed;
production ruperl development remains paused.
:::
