# Effectful callbacks inside mixed cleanup

`EffectfulUnwind` connects ordinary hash/array restoration to resumable
callbacks through a single **prepared** stack. Its frames are either an
ordinary `UnifiedScopes.Frame` or a callback request with an occurrence label.
Ordinary restoration calls the actual existing `restoreFrame` implementation.
Callback execution uses the existing `Callbacks.Provider` interface.

The provider receives a context containing the current ordinary machine and
its backend state. Every tick installs the provider's returned context, whether
it continues, returns or throws. The next older restoration therefore uses
post-callback state. It does not reload an entry-time snapshot.

## In-flight ownership and actual order

The cursor is either ready with pending frames, or active with one callback's
ticket, occurrence label, request, code and older frames. Its effective pending
list includes the in-flight callback at the head. There is no independently
mutable pending list that can disagree with that active head.

A callback dispatch creates the resumption code and records a start. Progress
retains the same ticket/request/occurrence and older frames. Actual return or
throw records its completion and exposes the older frames exactly once.
Throwing changes the current reason but does not abandon older cleanup. Ordinary
unsupported restoration blocks with its pending frame intact; that is a model
boundary, not a Perl exception promise.

The checked invariants establish:

- Completed full frames followed by effective pending frames equal the original
  sequence, including the current callback while it runs.
- Dispatch labels equal completed callback occurrences followed by at most the
  one current active occurrence. Fresh tickets alone would not establish this.
- From `begin`, the current reason is the fold of actual callback completions:
  the most recent cleanup exception wins; ordinary restoration preserves it.
- A terminal run records exactly its original mixed frame order. Infinite
  callbacks need not terminate or reach older cleanup.
- Every finite administrative tick/pause/resume schedule produces the same
  complete work state as the corresponding runnable ticks without those pauses.

Caller-supplied occurrence labels need not be unique. The correspondence law
is about positions and multiplicity in the pending sequence. A computed example
runs repeated identical STORE requests at different positions and checks all
starts and completions, without collapsing or replaying them.

The callback's code and post-effect state survive a pause, including a pause
after mutation but before a pending throw. Administrative suspension is not
cancellation delivery or an arbitrary change to external inputs. The comparison
uses the same deterministic provider and explicit state/input sequence.

## Why actual shared context matters

Probe 126 uses alternating ordinary and tied localizations. During unwind:

1. The younger ordinary hash localization restores the outer temporary cell.
2. Tied DELETE removes an initially absent key, sees `outer:mid`, writes
   `outer-written` into the currently selected ordinary hash cell, then throws.
3. Ordinary array cleanup reinstalls its saved cell.
4. Older tied STORE restores its backend value, sees `outer-written:arr`, then
   throws a different error.
5. The outer ordinary hash cleanup reinstalls the base cell.

The independently elaborated callback driver uses the actual current ordinary
context for its reads and writes. The model and ordinary Perl 5.44 agree on:

```text
body Dz seen-delete:outer:mid Sx=old seen-store:outer-written:arr end=store-error ordinary=base array=arr escaped=outer-written backend=old z=absent
```

This comparison checks the dynamic unwind suffix. The output adapter's `body `
is a fixed marker for the already-elaborated pre-unwind phase, not a proof that
source execution generated the prepared frames. The ordinary frames are derived
by the existing entry operations, while callback frames and the installed tied
backend state are supplied explicitly. The old `TiedHash.localize` script is
not also run, so no duplicate handler schedules these restorations.

Additional checked states expose the active pending-throw code after DELETE's
mutation, equality with pauses after every tick, repeated identical requests,
and a model-only perturbation that shortens the array after DELETE's mutation
but before its pending throw resumes. The unsupported array restoration is
encountered after DELETE throws. This is not the baseline Perl comparison or
an administrative stutter-equivalence example. The write/error survive, only DELETE was dispatched, and the three
failed/older frames remain pending. It has no Perl-equivalence claim for the
unsupported shrink behavior.

## Contracts not implied by these order laws

The generic provider can return arbitrary ordinary context. It could regress
the allocation frontier, manufacture invalid roots, change fixed bases or add
hidden legacy frames. None of that is ruled out by a trace-order theorem.
`Hygienic` is an explicit legacy-stack preservation contract. It is proved for
the concrete driver and applied to the prepared/final example, so that example
has no hidden competing legacy stack. Hygiene alone does not prove allocation
or general memory safety.

This increment does **not** yet establish:

- General Perl source preparation. TiedEntry now proves one explicit full-method
  save/arm/install bridge, including preparation and installation failure;
  arbitrary lvalue/RHS evaluation and nested local declarations remain open.
- Reentrant localizations or nested callbacks that push cleanup while an outer
  callback is active. The provider cannot mutate this outer cursor/stack.
- Bounds for scalar roots retained by arbitrary callback code, request or
  backend state, or their integration into the shared `UnifiedPool` proof.
- Callback cancellation delivery, arbitrary magic providers, destructors or
  complete source-level catch/initializer semantics.

The prepared stack, current-context handoff and suspension laws are a concrete
composition step. TiedEntry now supplies the explicit full-method tied-hash
save/arm/install bridge; see ENTRY. General source preparation and a provider/root
contract remain necessary before claiming end-to-end full Perl support.

Trace construction and provider computation have their own costs; list appends
can traverse history. Full-state equality is a semantic theorem, not a native
throughput, allocation or reclamation bound. A production VM would retain
resumption handles and need not keep these audit traces.

The later `Reentrant` adapter adds a bounded callback language with actual
ordinary local declarations and nested call continuations. It retains local
frames inside active callback control and composes with this outer engine.
Read REENTRANCY for its exact stack-history laws and remaining tied-local,
lexical-block and root-safety boundaries.
