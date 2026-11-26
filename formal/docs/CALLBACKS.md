# Effectful localization callbacks across suspension

This increment addresses a limitation of merely retaining an inert cleanup
list: ordinary Perl ties can execute user code while a localization is saved,
installed or restored. That code can print, mutate data or throw. It must not
be restarted when an async operation suspends and resumes.

## Checked suspension theorem

`Callbacks.lean` models resumable callback execution with a separate ready
program cursor and an active callback cursor. A request is consumed before its
callback frame is started. While active, the cursor holds that frame and both
completion handlers. Callback microsteps can emit effects and change provider
state before returning or throwing. Pauses can occur at every modeled boundary,
including after a mutation and before a pending exception is raised.

`administrative_suspension_refines_uninterrupted_execution` quantifies over
arbitrary providers, programs and finite pause/resume/tick schedules. It equates
the complete work state with an uninterrupted execution containing exactly the
runnable ticks. The equality includes current callback code, pending program
handlers, provider state, complete effect/control trace, ticket supply and
terminal outcome. Ticks attempted while paused do no work.

Requests receive monotonically fresh tickets. An active callback step cannot
issue a new request ticket; completion selects the success/failure continuation
saved when the request began. The audit proves tickets remain unique. The
stronger no-replay result comes from full execution equality, not from ticket
uniqueness alone: issuing a fresh ticket for an accidentally restarted request
would still be observable and would violate that equality.

This is a stuttering refinement, not a theorem that outside events are frozen
while a task sleeps. The comparison uses the same deterministic provider and
explicit state/input stream. Peer writes, clocks and external events must be
represented in a matching reference execution. Neither fairness nor callback
termination follows from a finite-schedule safety theorem.

## Concrete full-method tied hash entry

`TiedHash.lean` supplies a protocol and a small resumable provider for ordinary
hash-element `local`. Its backend distinguishes absent from present-undef.
The provider models EXISTS, FETCH, STORE and DELETE, with failures before or
after backend mutation. Its announcement, mutation and delayed-failure phases
make interruptions inside callbacks explicit rather than treating callbacks
as indivisible operations.

| Stage | If it fails | Restoration status |
|---|---|---|
| EXISTS | Propagate failure | No cleanup for this entry yet |
| FETCH for an existing entry | Propagate failure | No cleanup for this entry yet |
| Installation STORE after save | Run saved cleanup even if STORE fails before writing | Already armed |
| Body | Run cleanup with body outcome | Armed |
| Restore existing entry | STORE saved value, including undef | Issued once |
| Restore initially absent entry | DELETE key | Issued once |
| Cleanup callback throws | Continue older cleanups; later cleanup failure replaces current exception | Do not retry failed callback |

These protocol observations are independently captured from Perl 5.44.0.
Source probe 107 now has an executable model comparison; new probes 115-117
cover preparation/install failures, several nested cleanup failures,
before/after mutation, existing undef, and nesting the same key twice.
Their output includes callback order, final exception and backend state.

`nested_cleanup_handlers_flatten_in_lifo_order` proves that nested cleanup
handlers compose in reverse-localization order, including repeated keys.
`completed_cleanup_preserves_order_and_final_exception` is a universal finite
protocol-execution theorem: each pending request occurs in that order, failures
do not skip older requests, and the result is the last supplied cleanup error
or the original reason if no cleanup failed. It assumes those callbacks finish;
an infinite callback need not reach an older cleanup.

The bridge now connects the protocol relation to actual microsteps.
`terminal_run_has_actual_protocol_execution` proves that every terminating
execution from `begin` satisfies the protocol relation with the completion
history extracted from its actual trace. The active cursor retains the request
and ticket, and completion records that request with its actual reply or error.
The proof cannot choose a convenient hypothetical sequence of replies.

`suspended_terminal_run_has_actual_protocol_execution` carries the result
through arbitrary finite pause/resume/tick schedules. In `TiedHash`,
`suspended_driver_restores_actual_pending_order` consequently proves that the
actual terminating driver's cleanup completions have exactly the pending
request order and the specified final exception, for any provider. A callback
that never finishes can prevent termination; no fairness is assumed.

This bridge starts with an empty trace and a ready program at `begin`. It does
not assert the same whole-history property for arbitrary fabricated machine
records or arbitrary suffixes with preexisting history. The intermediate
`Finishes` relation supports backward simulation; it is not a claim that an
unfinished callback will in fact return. Arbitrary source-level Perl callback
behavior and elaboration into this machine still need their own refinement.

## Boundaries that remain explicit

- The concrete provider is one full-method tied hash. Missing-method fallbacks,
  tied scalars, whole tied aggregates and arbitrary magic providers are not
  generalized from it.
- The generic provider interface requires all callback state and effects to be
  represented. It does not itself prove correct source elaboration, runtime
  root capture, reentrant callbacks, IO integration or complete Perl frames.
- Administrative pause/resume is implemented. Cancellation *delivery inside*
  an active install/cleanup callback is not. The old scalar whole-task cancel
  transition must not simply replace this active cursor. A masking/defer policy,
  interruption handler or another explicit rule needs a separate proof.
- Script completion handlers carry cleanup continuations; the model does not
  claim a specific efficient native stack/closure layout. Existing retained-view
  selector bounds still apply, while semantic callback work is charged to actual
  program steps, not switches.
- Shared tie-object mutation remains subject to the study's inter-task sharing
  policy. This result prevents scheduler-generated replay; it does not make
  arbitrary shared provider state task-private.

The result strengthens the feasibility argument: effectful restoration can
retain exactly where it is across suspension, rather than emulating suspension
by repeatedly exiting and re-entering dynamic scopes. It does not complete the
full `local` compatibility proof.
