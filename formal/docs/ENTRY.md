# From tied entry to one armed cleanup frame

`TiedEntry` connects the explicit full-method tied-hash entry protocol to the
mixed effectful cleanup engine. This scope no longer starts with a supplied
restoration frame: successful save operations construct it before installation.
The input remains an already-evaluated key/RHS and a callback-script body for
one fixed tied object, not a parser for arbitrary Perl source.

## Save, arm, install, body

The compiled entry performs EXISTS, and FETCH if EXISTS reported presence.
A failed or invalid preparation reply terminates without arming a new frame.
Absence and present-undef remain distinct. After saving, the compiled control
issues an internal `arm(occurrence, restoration request)` VM operation. Its
atomic step pushes the frame and returns unit. Only then can installation
STORE dispatch.

The internal request type is distinct from external tied requests. User body
calls are lifted only to external requests, and the provider never receives
the pending cleanup stack. Strings resembling arm instructions remain output.
The code/request alignment invariant proves that a primitive arm cannot fail
or be executed as user callback code. Provider effects cannot forge an arm.

This is an operational claim, not just an interpretation of a completion
history. `arm_is_pending_before_install_dispatch` exposes the state immediately
after arming: exactly one frame has been added, all older frames remain as a
tail, installation is ready, and its start is absent from the new trace prefix.
Pausing there changes neither the stack nor provider state.

During any reachable entry prefix, the actual pending stack equals the reverse
of the actual arm-completion sequence followed by the original older stack.
A terminating compiled entry is classified as rejected preparation with zero
arms, or successful preparation with exactly one arm followed by installation
and body behavior. A throwing installation retains the armed frame and its
post-callback state, skips the body and terminates entry with that exception.
It does not retry or disarm restoration, even if installation changed data.

## Actual handoff and this scope's completion

The handoff is enabled only for a terminal entry cursor. It passes the actual
current ordinary/backend context, pending stack and outcome to EffectfulUnwind.
It does not reconstruct the backend or run the old script's restore handler.
Thus this scope has one restoration owner, alongside the caller's older mixed
frames.

The bridge compares new execution with the earlier `TiedHash.localize` protocol
through **this scope's first restoration**, not through arbitrary older cleanup.
The strengthened theorem assumes successful arming and a nonempty actual cleanup
log. It derives the first frame's identity from the actual stack-history law,
and derives its callback completion kind from the engine's completion invariant.
The caller supplies neither the attribution nor a convenient result.

This matters when an older callback has an identical request and occurrence
label. The new scope still owns the first list position. Its intermediate
reason is determined by that completion; an older restoration can later throw
a different error. Rejected preparation has no such first restoration belonging
to this scope, even if the older log happens to start with the same request.

The established direction is actual-run-to-existing-protocol **completion-trace
refinement**. The relation does not imply heap/effect equality between two
complete interpreters, nor realization of every old protocol history under a
particular fixed provider. Actual context handoff is checked separately, and
independent byte comparisons validate the concrete executions.

## The regression distinguishes identical older cleanup

Probe 127 prepares an outer tied localization, then exercises inner EXISTS
failure, FETCH failure, installation failure before/after mutation and a body
exception. The inner and older restoration requests are both `STORE x=old`;
the model deliberately gives them the same occurrence label too. The backend
counts actual restore invocations, raising `restore-first` then `restore-older`.

```text
exists: Ex Sx=old end=restore-first backend=old restores=1
fetch: Ex Fx Sx=old end=restore-first backend=old restores=1
before: Ex Fx Sx=temp Sx=old Sx=old end=restore-older backend=old restores=2
after: Ex Fx Sx=temp Sx=old Sx=old end=restore-older backend=old restores=2
body: Ex Fx Sx=temp body Sx=old Sx=old end=restore-older backend=old restores=2
```

These full inner entry/body/cleanup observations match ordinary Perl 5.44. The
older scope is caller-prepared, while the inner scope uses the new entry engine.
Its output adapter joins actual entry and cleanup effects; the body marker is
emitted by the compiled body, not inserted as a fixed output prefix.

A checked intermediate state pauses after arm and before installation. The
backend is still old, STORE has not started and both identical frames are
pending. The generic first-completion theorem is instantiated to show that the
new scope refines the old protocol with `restore-first`, despite the complete
engine finishing with `restore-older`. The first result is inferred from the
actual log rather than assumed.

## Boundaries

Entry and cleanup currently have separate ticket domains. When combining
control traces, a ticket must be identified by stage and local ticket number;
this increment retains the stage traces separately. The output comparison
concatenates effects, not bare control tickets. There is no global unique-ticket claim across the handoff.
Cookies are caller labels, not a uniqueness guarantee.

The body is a lifted script with external calls, output and an outcome. Nested
local declarations and reentrant locals during callbacks still need a control
integration proof. Source lvalue/RHS evaluation order, arbitrary tied objects
and missing-method fallbacks are not inferred from this one full-method entry
contract. A stalled callback need not terminate; arming is an abstract atomic
operation without native allocation-failure/cancellation delivery semantics.

The wrapper protects pending frames from user providers, but providers can
still return arbitrary ordinary memory/frontiers. Active code, requests, saved
values, body continuations and backend-held roots are not yet included in the
shared pool's allocation invariant. Legacy-stack hygiene alone cannot establish
those properties. No native performance or full-Perl theorem follows from this
completion-level bridge.

The subsequent REENTRANCY chapter covers callback bodies that declare ordinary
hash/array locals and invoke nested callbacks. It does not yet add tied-local
declarations to those bodies or establish their code/backend root bounds.
