# Writable parent cells with task-relative locals

`WritableParentView` extends the shared-parent bridge to occupied `undef` or
text, overwriting a strong reference, same-cell assignment and reinstallation
from an actual task-owned strong copy. Writes through one authorized scalar
alias affect every alias to that cell, while an array retained by another
value or a pending `local` keeps its task-relative view.

This joins parent-cell mutation to the existing shared-view ownership proof.
It still models one tracked array with text-valued children, not a general
object graph, arbitrary Perl assignment or complete mixed-container cleanup.

## Storage and ownership

A strong parent payload remains the actual singleton value in the reserved
source context. The new optional `Plain` field stores only `undef` or text;
it never duplicates a strong reference. When plain storage is present, that
source context has no values, frames or captured cells. Its array view has
retired, independently of whether real tasks still retain the array.

A plain scalar cell remains occupied while its holder aliases survive.
`load` returns `some undef` for occupied undef and `none` for an inaccessible
or detached cell. Array dereference stays separate: plain contents do not
select the former array. Copying a plain value into a scalar register is
outside this layer's strong-array-copy operation.

`target_count_separates_plain_cell_from_actual_owners` proves the maintained
target count equals the parent cell's zero-or-one strong occurrence plus real
tasks' value and frame owners. A plain payload adds no array owner; its cell
aliases still contribute their own cell-holder count.

## Overwrite and scope exit

`writePlain` loads the actual destination under its holder authority, publishes
the plain payload, then releases the old actual strong value through the
source context. If that was the last array owner, destruction occurs during
the write. The parent scalar remains occupied, and later alias releases do not
emit another array destructor. Writing plain over plain changes no array state.

If a task still owns the array through a value or local frame, overwriting the
parent retires only the source view. Its own local temporary remains selected.
A final frame exit restores its saved binding before destroying the array,
even while the parent scalar still contains replacement text.

The transition publishes the new plain payload before old-owner release. The
bounded destructor observes only its own array element; this does not prove
that reentrant DESTROY can inspect the newly published parent. No callbacks,
assignment hooks, magic, destructor exceptions or resurrection are added.

## Reinstallation and same-target assignment

`writeCopied` independently loads the destination alias and the selected
task's actual source value register. It checks the full target identity and
shared liveness. With a plain destination, fresh source admission copies the
donor's current unlocalized shape. A donor with pending locals is rejected;
this is an explicit async admission policy, not a sequential Perl restriction.
Successful reinstallation adds exactly one array owner, preserves the scalar's
alias list and restores the real caller selector. The RHS copy remains owned.
It never reconstructs an old source shape from a stale catalog.

When the destination already holds this same array, the bounded ordinary scalar
assignment is an identity update after source and destination validation.
`writeAlias` checks both actual alias registers for a same-cell assignment;
a foreign source or foreign destination is rejected. `writeSelf` is the one-
register shorthand. The singleton-cell model has no different source cell or
assignment hooks whose effects this shortcut could omit. Same-target assignment
with the parent as sole array owner causes no transient death or weak expiry.

## Composition and comparison

`finite_writable_schedules_preserve_cell_and_view_ownership` covers task-view
commands, plain writes, copied-value reinstallation, same-cell/self assignment,
strong parent copying and indexed alias release. Both strong and plain cell
release retain the independent peer-release support of the previous model.
The writable action set does not yet acquire additional aliases after
initialization; general sharing, messages and source evaluation remain separate.

The checked executions include occupied undef with two surviving aliases,
immediate array destruction during overwrite, frame-only retention across text
replacement, restoration-before-destruction, actual-copy reinstallation after
restoration, rejection of a localized donor, committed private-shape admission,
same-target identity updates and foreign/missing source/destination controls.
Complete overwrite, frame-exit and reinstallation schedules actually succeed
from a proved-valid initial state and preserve the full invariant.

Probe 148 independently checks four ordinary Perl cases. It uses a helper that
returns an alias to a lexical scalar, avoiding an unintended extra lexical
holder. It compares immediate overwrite destruction with surviving aliases;
text overwrite while a frame retains the array; reinstallation from a real
copy after an ordinary shared element write; and assignment through two
separate aliases with both registers checked by the model. The renderer uses
actual payloads, view reads, weak liveness and every interval's event delta.
It matches all four output lines on installed mainline Perl 5.44.0.

## Remaining integration

Replacement with another object, weak RHS normalization, hash membership and
parent-hash teardown are not yet lifted from CapturedWrites. Object-valued
children, mixed tagged hash/array frames and general callback observers remain
open. Fresh re-admission and final-source-view selection keep their existing
explicit async policies. Plain register copies, new alias acquisition and
source-level evaluation need further commands and contracts.

Indexed aliases and text arenas retain their list costs. Fresh source admission
attaches the donor's positional child inventory; retirement releases its own
inventory. No whole-heap copy or owner census is introduced, but no native
constant-time register, compressed persistent-view or bounded whole-operation
cleanup result follows. Operations remain atomic, without a native concurrent
publication, weak-upgrade or last-release protocol.
