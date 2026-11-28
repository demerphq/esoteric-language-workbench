# Callback captures over the current shared heap

The callback pool now composes effectful cleanup with a single shared heap and
allocation frontier. Each retained task payload contains its views, captured
cells, backend, control cursor and pending cleanup. On every tick, the runtime
reconstructs a context using the current shared heap/frontier. It does not
commit a suspension-time heap snapshot when a callback resumes.

This is a bounded allocation-safety result. It does not establish reclamation,
collector correctness, complete Perl heap reachability or root completeness for
arbitrary higher-order callbacks. The earlier reentrant callback interpreter has
not yet been instantiated against the new provider contract.

## The explicit contract

`CallbackPool.lean` defines descriptors for backend, request and code cell
roots. Pending ordinary restoration frames contribute saved hash/array cells;
active callback requests and code contribute their own descriptors. The
ordinary-pool projection preserves actual pending ordinary frames. Backend,
ordinary captured references, base bindings and current views are also included.

The provider must establish:

- Starting a request produces code whose declared roots are already allocated.
- Every tick preserves ordinary machine root bounds, empty legacy frame stack
  and the updated backend's root bounds.
- Base bindings/shapes remain fixed and the shared frontier never regresses.
- A continued callback's declared code roots lie below the resulting frontier.
- An existing cell outside the executing code's declared access roots keeps its
  value. Fresh allocations may initialize cells at or above the input frontier.

Lean proves the outer cleanup step preserves these bounds, then proves all
tasks retain them across arbitrary finite interleavings of callback ticks and
the modeled allocation primitive. The executor updates the chosen task and
shared heap/frontier; the universal quantification over peer roots is in the
proof and does not require a runtime peer scan.

Separate laws show that allocation preserves every older cell's contents, and
that callback ticks preserve old cells outside the executing code's access
roots. Arbitrary callback writes to listed roots may intentionally change
shared values. Freshness and isolation do not imply value isolation.

The generic contract is conditional. A caller-supplied root list alone cannot
prove that a Lean function does not hide another reference or a stale heap.
Root completeness, read mediation, object reachability and source/extension
provider refinement remain obligations for such code. The task payload itself
has no heap/frontier fields; a higher-order code type could still hide them.
Historical traces/completions are ghost observations, not program roots in
this engine. A production runtime must erase that instrumentation or account
for any references it actually retains.

## A continuation-only reference

`CallbackPoolExamples.lean` instantiates the contract with closed first-order
code and explicit return environments. Backend and requests are unit values.
There are no arbitrary function-valued continuation environments in this witness.

Task A allocates a fresh cell containing `held` into an otherwise empty array.
It captures that cell's identity in a return continuation, clears the array
binding and suspends in a callee. Every task's ordinary roots, including actual
saved restoration frames, are proved not to name this cell. Pending callback
requests capture no cells. The retained return environment is the code root.

Task B allocates a cell containing `peer`. Task A then crosses the return
boundary and actually dereferences the cell identity from its environment
through the current context. It reads `held` while preserving B's value and
advanced frontier. A later allocation uses the next new identity. Generic laws
prove root bounds for the whole execution, alongside the concrete values.

The return-environment descriptors agree before/after the callee returns. Every
terminal code read is in its code descriptor, and a checked accessor law ties
that descriptor to the actual heap dereference. Capturing the array element
also obtains an allocated cell through the checked current-shape interface.
This closes the descriptor obligation for this deliberately small code family;
it does not enumerate references inside the general reentrant DSL's closures.

Two further witnesses expose the semantic boundary. Committing a context from
before B's allocation loses its value/frontier while B still retains the cell,
violating root safety. Separately, a model-only intentional write to A's saved
cell is observed on resume. That write is not an allocation-only peer action;
the example asserts live shared reads rather than preservation under all writes.

## Core-design consequence

Resumable VM frames need explicit, inspectable capture environments. A small
set of first-order control constructors, or compiled frame layouts with root
maps, can make those captures precise. Opaque host-language closures need an
additional capture/read contract. Provider calls must use current shared state
on resume and obey write footprints; a root-bound theorem alone cannot enforce
that behavior.

Perl-compatible deterministic destruction and weak references constrain lifetime
management; the later LIFETIME chapter establishes a bounded direct-owner
ledger. This allocation-safety model does not discharge those requirements.
The frontier uses unbounded natural IDs,
provider ticks are atomic model steps, task maps are function-valued and array
shapes are dense lists. Native concurrency, finite-ID reuse, collector barriers,
destructor timing, cancellation and end-to-end performance remain open.
