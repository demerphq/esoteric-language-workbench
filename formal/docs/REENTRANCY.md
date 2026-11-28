# Reentrant callbacks and ordinary locals

A callback can now create ordinary hash/array locals, invoke another callback,
and handle its return or exception after the callee restores its locals. The
adapter runs inside the existing effectful cleanup engine, so older outer
restorations wait for the complete callback execution. Suspension retains the
nested code, restore frames, call continuations and current context.

## Construction and checked laws

`Reentrant.lean` interprets a small callback language. Its instructions are
finish, emit, resumable primitive request, reentrant call, ordinary hash local
and ordinary array local. Calls push a return boundary. Local declarations use
`UnifiedScopes.enterHash`/`enterArray` to allocate the temporary cell and save
an actual restoration frame. No caller supplies a hypothetical saved frame.

Finishing either normally or exceptionally restores the actual top local frame
against current state. Crossing a return boundary passes the completion to the
caller continuation; that continuation can catch or propagate the exception.
A local's body extends to the next call-return boundary or callback exit. The
language currently has no separate mid-callback lexical-block continuation.

An identity-sensitive ghost history records actual pushes and pops of both
local frames and return boundaries. Lean proves that each interpreter step
preserves the exact stack/history relation, and that successful entry counts
equal completed restorations plus pending local frames. Equal frame values do
not need distinct user labels. The history retains positional multiplicity.
This history is proof instrumentation, not a required production runtime log.

A callback cannot report return or throw while its internal stack is nonempty.
Together with the count law, a completing callback has restored every local it
armed. The nested obligations are preserved by actual `EffectfulUnwind.step`
and arbitrary finite runs, rather than only by a standalone nested interpreter.
The existing outer engine's full-state pause/resume law applies to this adapter.

## Independent execution and suspension witness

Probe 128 independently defines tied Perl methods. During restoration, STORE
localizes an ordinary hash element, then calls FETCH. FETCH localizes the same
hash element and an array element, captures a reference to its temporary scalar,
mutates it and throws. STORE catches the error and either returns or throws a
new error. An older STORE observes the restored caller state. The final escaped
reference still observes the mutation of the inner temporary scalar.

The Lean elaboration starts with the outer scopes already prepared. It covers
the executed callback bodies and their ordinary local declarations, followed by
older tied and ordinary cleanup. It does not claim source elaboration of those
outer tied declarations or implement the tied backend's otherwise-unobserved
stored values. Exact stdout is compared for both catch and rethrow executions.

The administrative-suspension example pauses between every transition. A
separate checked prefix stops immediately after the inner mutation/event and
before its pending throw: the inner array/hash locals and caller boundary remain
live, with no outer cleanup completed. Resuming preserves the complete result
and does not duplicate the event.

A model-only perturbation removes the array shape at that prefix. Its later
restoration is unsupported. The nested adapter retains the pending frame and
stalls with `.more`; the outer engine keeps the callback occurrence active and
runs no older cleanup. The adapter's `blocked` flag is true while the outer
engine's separate flag remains false. This is an unsupported model boundary,
not a specified Perl exception or a Perl-equivalent perturbation.

## Boundaries

This is reentrant callback execution with ordinary locals. It does not yet
support a tied-local declaration inside a callback, including reentrant
save/arm/install/restoration callbacks. Primitive effects and elaborator/body
closures still require allocation/root safety contracts. The adapter has not
been integrated with the shared task pool, cancellation delivery, destructor
execution or general source lvalue evaluation. Existing dense-array limits
remain. No complete Perl reentrancy theorem or native performance result is
claimed.

The later CALLBACK-ROOTS chapter adds a shared effectful pool with explicit
provider contracts and a closed first-order continuation witness. It does not
yet instantiate these contracts for this higher-order reentrant interpreter.
