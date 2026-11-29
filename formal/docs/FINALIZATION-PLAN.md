# Planning: effectful automatic finalization

This is a proposed next-layer protocol, not a proved extension of the current
callback-free release theorems. Astra independently checked the language
controls below on ordinary Perl 5.44.0 during planning. A joined executor must still be added before claiming formal coverage.
The tracked probe below now records the argument-cell observations.
The observations concern ordinary execution before global destruction.

## One ticket per automatic episode

A last-owner transition creates a unique automatic-finalization ticket. Keep
the object body and its selected task view available. Creating the ticket must
not replay a destructor already dispatched for the same episode. Explicit
Perl calls to the DESTROY method remain ordinary calls and may nest inside an
automatic callback. A later last-owner episode after resurrection may invoke
DESTROY again; this is not duplicate dispatch of the first episode.

The fixed own-element observation in MixedLifetime currently has no guest
callback. Its staged pending-owner Boundary is not a complete suspended
finalizer state. A resumable callback needs an explicit continuation, root
inventory, ticket and return/exception policy. Preserve callback effects and
resume cleanup in the post-callback state.

## A real read-only argument scalar

Automatic invocation supplies a scalar cell containing an ordinary strong
reference to the object. The original cell is read-only. Direct assignment or
weaken through it raises a read-only error; the referent remains mutable.
Localizing the argument array slot to a fresh cell succeeds. Read-only status
belongs to the cell identity, not to every copied value or every slot selecting
that cell. An escaped reference to that cell remains read-only after return.

Keep an invocation-owned holder of that actual cell independently of mutable
argument-array entries. Removing all @_ entries does not make a weak reference
to the argument cell expire while DESTROY is still executing. A hidden duplicate
payload or a body-only pin does not establish that scalar-cell identity law.

The cell contributes one referent owner while occupied, regardless of its
number of holders. Direct value rescue creates another owner. Escaping a cell
reference adds a cell holder and retains its one existing strong value.
No borrowed-cell promotion or C reference-count layout is required.

On return, release internal argument-array holders and the invocation holder
before deciding resurrection. Otherwise the runtime's own argument would
always look like an external rescue. During this cleanup the active ticket
prevents starting a duplicate automatic episode. If external owners remain,
keep the object and its weak observations live. Otherwise retire its weak
identity and release actual child edges in the required order.

## Acceptance controls

After the first callback has cleared @_:

| First callback retains | Weak argument cell during callback | Weak object during callback | Weak argument cell after return | Weak object after return | Automatic calls after releasing rescue |
|---|---|---|---|---|---|
| Nothing | Live | Live | Gone | Gone | 1 |
| A copy of the argument value | Live | Live | Gone | Live | 2 |
| A reference to the actual argument cell | Live | Live | Live | Live | 2 |

Also check failed read-only payload mutation, successful local slot rebinding,
successful referent mutation, ordinary explicit nested DESTROY calls, and weak
cell retirement before forwarding its final detached strong value into object
release. Do not infer the argument policy for all explicit method calls from
the special automatic invocation.

## Concurrency and storage obligations

Logical owner counts, live cell holders and physical body/header pins remain
different quantities. A ticket and an invocation cell must be represented in
actual VM continuation roots before suspension. Weak upgrade, publication,
last-owner arbitration and ticket completion need a native synchronization
protocol. A live generation-tagged handle must never accidentally name a reused
slot. Rust backing counts cannot replace guest-visible lifetime rules.

Retaining an immutable metadata root is insufficient if it becomes an extra
owning snapshot of obsolete guest values. Structural deletion must retire
actual edges, preserve escaped scalar aliases and avoid hidden fallback owners.
Shared persistent view-node support counts need a separate refinement proving
zero-owner equivalence; that optimization is not part of the current counters.

Destructor exceptions, cancellation while a callback is suspended, arbitrary
closure roots, cycles and global destruction remain explicit obligations.

## Tracked evidence

Probe 152 now records the three argument-owner controls, read-only assignment
and weakening errors, local slot rebinding, referent mutation and the escaped
cell's persistent read-only status. It clears @_ before the during snapshot
and retains no extra strong argument-cell temporary. The three rows distinguish
an invocation-held real cell from a body-only pin or a duplicated payload.
This is independent oracle evidence, not yet a Lean execution comparison.
