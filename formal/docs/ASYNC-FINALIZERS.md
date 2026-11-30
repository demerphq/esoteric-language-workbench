# A finalizer that waits for another task

The checked rendezvous now lets a real last-owner callback suspend while a
peer task runs, reads its own localized binding, updates a shared scalar and
acknowledges. The callback resumes at its saved instruction with its original
local and readonly argument, sees the peer's update, and finishes through the
existing native release path. This removes the earlier experiment's restriction
that all switching occur after callback completion for this admitted slice.
Ordinary Perl supplies no async oracle; these are proposed execution policies.

## One shared heap and a runtime-free capsule

`TaskFinalizerCapsule.Shared` holds the one current arena, counters, native task
roots, target episode guard, dispatch frontier/history and readonly metadata.
`Control` holds code, PC, owner task, ticket identity, pause/done/registration,
invocation, arguments, saved argument locals and private-retirement metadata.
It contains no runtime or heap snapshot. Focusing reconstructs a temporary
native cursor against the current shared heap, selecting the callback owner.
Packing keeps the entire returned heap and its actual control.

Lean checks the owner-aligned round trip, current-heap/frontier use, selector
independence and exact native root inventory. Invocation, arguments and saved
argument locals each contribute their actual holder occurrences once. Ticket,
PC and observation history own nothing. Private-retirement metadata does not
add roots already supplied by the native task view. Structural context roots
remain separate; a generic multiplicity transport handles their list ordering.
This is logical storage decomposition, not a native memory-layout refinement.

Native `Aligned` applies to the owner-focused cursor. Scheduler selection may
name the peer while that capsule is parked. Peer operations never obtain the
suspended callback's argument array as their own argument environment.

## Request, publication, acknowledgment and resumption

`TaskFinalizerRendezvous` admits running, waiting, answered and finished modes.
Requesting consumes running mode, parks the single capsule and selects the
requested peer. The outstanding request records its identity, active target
ticket, owner, peer and saved instruction position. A reply requires that
selected peer and matching current ticket/owner/PC. It reads that peer's actual
context and publishes a write through its actual loaded cell before changing
to answered mode. Only answered mode permits one owner resumption.

The internal peer writer requires an occupied nonstrong old payload and actual
writability under the shared readonly metadata. It cannot cause a second death
or overwrite a readonly argument scalar. Generic laws preserve full framed
ownership, domain, native/ticket alignment, code/position and history through
that actual write. Access authority comes from the rendezvous's peer view;
the lower-level scalar writer alone is not a source-language access API.

Waiting blocks owner ticks, early resume and ordinary continuation return.
Answered mode rejects another reply; running mode rejects another resume.
Default native ticks preserve the full boundary and advance exactly once.
Only actual completed native return permits the owner continuation-return gate.
The target guard and consumed registration reject another automatic episode or
cursor start while parked. A state-threaded schedule is authoritative; arbitrary
reuse of historical mathematical states is not another live registration.

`Boundary` expresses full native callback validity over current roots. It does
not certify that every handwritten mode/request record has an actual producer.
The concrete construction supplies that provenance through actual entry and
successive request/reply/resume operations. No claim of general reachable-phase
adequacy for arbitrary client-created Pool records follows from Boundary alone.

## Actual checked construction

The witness starts from the existing admitted two-task heap. Actual local entry
creates `owner-local` and `peer-local` at the same source position in their
respective structural views, saving the original scalar in both frames. Actual
peer pop removes one holder of the child. The owner's actual pop then removes
the last holder, enters the real finalizer and creates its readonly argument.

The observe instruction executes at PC0. At PC1 the owner requests peer work.
The peer observes `peer-local`, changes the separately shared scalar from `b`
to `peer-update` and replies. The owner resumes at PC1 observing `owner-local`,
the unchanged argument and `peer-update`. Clear and finish then execute at PC1
and PC2. The target weak reference remains live while parked and after reply;
actual finalization retires it once, removes the argument cell and preserves
both active local views and the peer's shared update. The event trace contains
one request, reply, resume and each native instruction exactly once.

Every full boundary derives from the initial admitted heap and generic actual
publication/cleanup laws. The whole six-action schedule returns the actual
completed state. The owner continuation-return gate is closed until then.

## Limits and next evidence

One target and one capsule are admitted. Peer actions are plain writes with no
other death; two simultaneous finalizers, general callbacks, cancellation,
resurrection races, arbitrary providers, fairness and native atomic weak upgrade
remain open. The outer arrays remain explicitly admitted; their general object
association lifetime is unchanged. No throughput, lock-freedom or automatic
backend refinement follows. Next exercise the same ownership/control trace on
two native Rust workers with real channels and no lock held over suspension.

Astra-high accepted this bounded seam. The current Lean `reply` consumes the
current waiting phase directly; it does not accept an externally supplied
message ID. `guestReturn` is a gated runtime inspection, not a guest step.
The native evidence must test two requests at the same ticket/PC with a delayed
duplicate reply from the first arriving during the second. Use explicit request
identity matching or distinct reply channels; ticket/PC alone cannot distinguish
those messages. This transport obligation is not discharged by the current
one-request fixture.
