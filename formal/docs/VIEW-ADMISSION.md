# Explicit view admission and weak reacquisition

`ViewAdmission` extends the shared text-array lifetime model with dynamic
admission. A retired task can acquire a fresh view of a still-live object,
without reconstructing a stale base or copying another task's pending locals.
The transition preserves exact logical ownership and composes with existing
view operations through a finite-schedule theorem.

This is a proposed async access policy, not an ordinary Perl language rule.
Ordinary Perl has no built-in pair of asynchronous structural views from which
an oracle could choose a donor. All new examples are Lean constructions; the
existing fifty independent Perl probes remain unchanged.

## The admission contract

The selected recipient must have no view, no incoming strong values and no
pending local frames. It may still hold escaped element-cell references.
The explicitly designated donor must have a present shape, no pending frames,
and an actual strong reference to the tracked object in the requested value
register. The shared generation registry must say that target is live.
An empty array shape is a present view; it differs from an absent view.

The command represents an **authorized handoff**. Designating a donor task is
not itself a real actor's permission to inspect that task. Authentication,
mailboxes, source access mediation and cross-worker synchronization are outside
this model. The operation copies a strong value; it does not move or consume
the donor's value.

A successful admission installs the donor's current ordered cell IDs and one
new independent strong value in the recipient. It imports no frames or donor
captures and preserves all of the recipient's own captured cell IDs. Every
other task record stays unchanged. The arena payloads, weak registry, event
trace and selected task also stay unchanged.

The object counter increases by one. Each cell-holder counter increases by
its number of positional occurrences in the donor shape. Duplicate positions
count separately. Attaching a view neither clones scalar cells nor copies text
payloads; ordinary writes through those shared cells remain observable by both
tasks. Subsequent structural rebinding remains private to the selected view.

`authorized_admission_succeeds` proves actual operational success from these
guards. `admission_preserves_shared_ownership` proves validity of every
successful strong admission. `installation_has_exact_inventory_delta` checks
recipient/peer records and root multiplicities independently of the cache.
Attachment derives its cells from an existing donor inventory and proves their
positive holder counts; no new-cell or distinct-position assumption is used.

## Weak access has two cases

The shared fixture observer is an explicit weak-handle input. The model does
not claim it is a weak register privately owned by the recipient. Both weak
operations require its full handle, including generation, to match the target
and consult current shared liveness. A mismatched handle is rejected even if
its own registry entry happens to be live.

For an **inactive** recipient, `fromWeak` also requires the same authorized
strong donor slot and unlocalized shape as `fromStrong`. The weak reference
alone supplies no structural view. This intentionally restricted recipe creates
one new strong occurrence without consuming either the observer or donor.
The generic success and preservation theorems cover this path.

For an **active** recipient, `upgradeActive` adds one strong value without
replacing its shape, frames, captured cells or arena. No donor is needed, and
no existing strong value register is required: a local frame can be the task's
only owner. `active_weak_upgrade_preserves_ownership` and
`active_upgrade_keeps_entire_arena_and_view` check this case.

These are serial atomic transitions. The live check and acquisition have not
been refined to a native atomic weak-upgrade protocol. A dead target cannot be
readmitted; generation allocation/reuse and general resurrection remain open.

## Discriminating construction

Task A structurally rebinds element 2 to `A`, captures that cell and retires its
view. B rebinds its own element to `B` and temporarily localizes it to
`temporary`. Both strong and weak admission of A are rejected during B's local.
After B restores, weak admission succeeds: A reads `B` through its fresh view
and still reads `A` through its escaped cell reference.

An ordinary write of `shared` through A's admitted view is visible to B. A then
structurally rebinds its own element to `Anew` and retires again. B's final drop
destroys the array observing `shared`; A's captured `A` cell remains readable
until its separate holder is dropped. That last cell release adds no second
array destructor. The complete execution both succeeds and satisfies the
shared ownership invariant.

Additional controls check duplicate positions, missing donor registers,
duplicate admission of an active task, stale generations, dead targets, and
an active weak upgrade from a frame-only owner that preserves its current
private temporary.

## Costs and remaining design decisions

Admission visits the donor's shape occurrences to attach child holders. It
has additional radix-key, list and task-map representation costs; no overall
linear-time or constant-time task-creation bound is claimed. It does not scan
other tasks' views. Selector switching still changes only the selector and
performs none of this attachment work. Persistent shared view-node ownership
needs a separate refinement to compress attachment and detachment.

Fresh re-admission deliberately discards the recipient's prior structural
edits; an escaped cell remains accessible only through its actual holder.
Preserving a prior non-owning task/object association would require a different
policy with explicit retention and cycle costs. The donor restriction prevents
inheriting this target's pending local frames, not arbitrary transitive data
leaks or mutable sharing. A generic donor chooser is not supplied.

This layer still tracks one object with text-valued children and independent
strong value registers. A single shared parent cell must own its referent once,
regardless of how many tasks can read it. Joining that parent-edge ownership,
object-valued children and mixed tagged cleanup to admission remains the next
integration obligation. General destructors, cycles, callbacks, incremental
cleanup, native parallel races and efficient native maps remain outside the
proved model.

The successor SharedParentView now joins one fixed strong scalar slot to this
layer. It distinguishes reader cell handles from actual independent copies and
preserves caller-relative local access. See SHARED-PARENT-VIEW; writable parent
contents, hash teardown and mixed object graphs remain separate obligations.
