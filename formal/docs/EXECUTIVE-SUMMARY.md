::: {.executive-page}
# The runtime model for async-friendly Perl

**Executive summary — proposed architecture and checked scope**

**Proposal.** Use one current shared heap, with a retained binding/shape view
and resumable VM state for each task. Implement `local` by changing the task's
selection of a binding, while preserving the identities of the actual scalars
and objects. Do not reinstall every localized binding into global storage when
switching tasks.

## What the runtime stores

1. **Shared heap:** stable scalar-cell IDs and object IDs. A scalar cell holds
   its current value, which may reference an aggregate object. The runtime also
   maintains logical ownership counts and object liveness. String bytes and
   unchanged map structure may share copy-on-write backing.
2. **Per-task views:** persistent maps that select a scalar-cell ID for each
   admitted place. A place is a package slot or a pair such as **(hash object
   ID, key)**. Arrays also need a task's current shape and saved signed selectors.
   Tasks retain view roots, VM instruction/call state, cleanup frames and all
   references needed by suspended execution. Unchanged map paths are shared.
   A proposed per-aggregate contextual-view flag selects direct or task-specific
   storage independently of existing magic/tie metadata.
3. **Access routes:** an aggregate-element lookup uses direct storage when
   unflagged and the current task's view when flagged. Admitted dynamic slots
   use the task's selected binding; ordinary lexical slots need no view-map
   lookup. A captured scalar reference addresses its cell directly in either
   mode, including after promotion. Hash aliases use the same object ID and key;
   ancestor rebinding cannot redirect a captured restoration target.

Ordinary assignment changes the selected scalar's contents, so aliases to that
cell see the change. Localization instead changes which cell the place selects.
These are distinct VM operations.

## How `local` works: a concrete example

For `my %foo = (bar => [1,2,3]);`, let hash object **H**, key **bar**, select
cell **C1** holding the array reference. Tasks A and B have been admitted to
views selecting that cell.

1. **Enter:** A executes `local $foo{bar} = { a => "b" }`. Allocate cell **C2**
   containing the hash reference. Save the captured place and its previous
   binding state in A's cleanup frame; change only A's selection of H/bar to C2.
2. **Access:** A's element lookup now selects C2. B still selects C1. A scalar
   reference captured before localization still addresses C1 directly; writes
   through it remain in the current heap even while A sees C2.
3. **Suspend:** retain A's view roots, cleanup stack and VM position. Select B's
   task descriptor. No heap snapshot or walk over A's localized places is needed.
4. **Resume:** select A's retained descriptor against the CURRENT heap. Peer
   writes and allocations survive; A's H/bar selection still identifies C2.
5. **Leave:** restore H/bar's saved binding state in A's current view. Here it
   selects C1 again, with writes to C1 intact. Drop A's holder on C2; an escaped
   scalar reference can keep C2 alive. In general, release the actual displaced
   cell, which may differ from the original temporary. Restore only this place,
   preserving unrelated edits; previous absence restores absence. Arrays use
   their captured identity and saved selector against current shape.
:::

::: {.executive-page}
# Lifetime, evidence and implementation boundaries

## Destruction belongs in the resumable VM

Count logical scalar holders separately from strong object owners and physical
backing references. Several aliases to one scalar share its single stored object
reference; independent copied strong values add owners. Cleanup releases actual
current values in the required order. If release starts a destructor, retain its
arguments, instruction position and exact caller while it waits. Resume on the
current heap; consume its callback authority once on return.

An active finalizer guard prevents duplicate automatic dispatch and preserves
admitted weak-reference lifetime until retirement. A surviving scalar alias or
another strong owner can keep the object alive. Native backing refcounts alone
cannot implement this language-level lifetime contract.

## What the evidence establishes

The study has **2,394 audited Lean declarations, 69 ordinary Perl 5.44.0 probes
and 53 executable model comparisons**. In the bounded two-task, two-target
finalizer kernel, successful callback, request, peer-pop, reply and resume steps
compose safely through every successful supported schedule prefix. Its callback
bodies and child graphs remain restricted.

**Five native Rust tests** exercise two real workers over one current VM. The
suspended owner A retains its private local and original ticket while the peer's
finalizer B runs. A resumes on another worker and resolves both its local and
the peer's shared write through its own view. Two deliberate mutations separately
show why a busy peer and an obsolete acknowledgment must prevent resumption.
Actual copy-on-write byte mutation and selected-task preflight are also checked.

## Performance and threads

Selecting already retained task descriptors has constant selector work in the
stated model. Reinstalling N differing bindings requires at least N writes.
Map updates have key-path costs; task admission, allocation, cleanup and
reclamation remain separate work. Equal bindings can retain private backing
trees, so memory retention also needs engineering.

Task identity is independent of worker identity, supporting movable continuations
and worker pools without legacy Perl thread cloning. The native experiment
serializes VM transitions with a mutex; it establishes migration and overlapping
lifetimes, not scalable parallel memory safety or throughput. Actor messaging
needs explicit mutable ownership-transfer or synchronized-sharing rules.

## Remaining gates and next phase

- **Language coverage:** complete source/provider and alias refinements, including
  magic/ties and difficult array cases. Visible tied callbacks and external
  environment observers require explicit virtualization or sharing; switching
  must never replay their effects. Task admission and structural-sharing policy
  are proposed async semantics, not facts inferred from sequential Perl.
- **General lifetime and concurrency:** extend arbitrary destructor/strong-graph,
  resurrection, cycle and cancellation behavior; refine atomic weak upgrade,
  generation reuse, counter limits and scalable reclamation. Define spawn/fork,
  actor transfer and abandoned-generator policies.

The framework supports a bounded Rust prototype of this model. Full Perl
compatibility remains unproved, and production ruperl development remains paused.
:::
