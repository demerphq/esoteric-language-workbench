# Element views with logical ownership

`ElementOwners` now joins an actual radix binding view to the scalar-cell
ownership counters. The bounded construction has two admitted places per
logical task, a fixed task set and fixed base metadata. It checks localization,
point restoration and a model-level structural rebind, together with scalar
aliases, copies and writes. Every successful finite supported schedule preserves
view/ledger agreement, exact counters and two-way cell coherence.

This connects binding identity and lifetime at an ordinary hash entry. It does
not yet combine the earlier ARRAY-to-HASH payload example, general array-shape
changes, mixed-path evaluation and callback/destructor execution into one model.
Those remain required parts of the project, not exclusions from the target.

## What owns a cell

Each task has an `AggregateViews.View` radix root, a concrete pair of current
cell identities and an ordered restoration stack. Each frame saves the target
place, its raw override and the resolved old scalar identity. A raw inherited
entry is represented by `none`; restoration erases that override against the
current root with the existing `HashScopes.restoreKey` operation.

The projected scalar pool reserves `Task.saved` for a canonical logical ledger:

```
[current first, current second] ++ saved-frame cell identities
```

`Aligned` proves that the pair equals actual radix resolution and that the
ledger is precisely this ordered list, with the right multiplicity. It also
checks that each saved raw entry resolves to its saved identity under the fixed
base. The pair, raw frame and ledger are correlated representations: they do
not each contribute another logical owner. Distinct places, frames or tasks
selecting the same cell do contribute distinct holder occurrences. The strong
value stored in that occupied cell still contributes only once to object
ownership.

`Task.slot` remains separate scalar destructor-observation context; ordinary
escaped aliases use `Task.captured`. A restricted delegate type exposes capture,
copy, write and drops. Raw scalar entry/leave is unavailable: it could otherwise
consume the adapter's live-entry ledger heads rather than an element frame.

Base metadata is a nonowning description of fallback identities. A live
inherited selection owns its cell, as does a pending frame that will restore
that inherited selection. Once all selections, saved frames and aliases are
gone, the old cell can die even though metadata still names it. Arbitrarily
resetting a view or spawning a new task with an empty inherited view could then
expose a dead identity; those operations require separate validity rules and
are not admitted here. Cell IDs are not reused.

## Actual operations and checked transitions

Localization resolves the selected radix entry, allocates a fresh scalar,
installs its override and saves the old raw/resolved binding. The old current
holder becomes a saved-frame holder; it is not duplicated. Only the fresh
holder and its content owner are added to the counters.

Exit restores the captured raw entry in the current root, updates the pair and
ledger, and then releases the outgoing binding holder through the verified
counter path. An escaped temporary can survive this release. Restoring an
old whole root would discard unrelated edits; the point-restore theorem proves
that the other admitted entry's current override is unchanged.

Structural rebind installs a fresh selected cell without adding a restoration
frame, then releases the old binding holder. This is an explicit model
operation, **not** ordinary Perl `$h{k} = value`: ordinary assignment writes
through the existing selected scalar, preserving aliases. Nor does this atomic
operation claim to implement the observable delete/reinsert protocol.

Entry and exit update two ledger heads and push/pop one frame. They reuse the
existing frame tail via `drop 2` or `drop 3`, not by mapping over all frames.
The current pair is a concrete record; it does not accumulate function overlays.

The proofs derive count changes from these actual list and cell transitions.
Entry preserves exact tables and coherence. Exit/rebind establish the kernel's
pending-release topology, then refine scanning `releaseCell` on the resulting
current pool. Restricted scalar commands inherit the prior exact reference
projection and preserve the ledger. All supported action steps and successful
finite schedules preserve `Valid = Counted + Aligned + Coherent`.

This is not a new whole-language bisimulation. The structural operations have
explicit view/root transitions and checked release refinement; the finite-run
theorem proves preservation of those three invariants. It does not prove a
Perl source elaborator or full provider behavior.

The identity bridge `admitted_place_agrees_with_existing_entry` connects these
two admitted tags to `AggregateViews.entry` under matching canonical encoding
and fixed `.cell` base-entry assumptions. It applies to the supplied canonical
place, including hash object/key identities. It does not identify the older
`Datum` heap with the new strong/weak scalar payloads or supply general key,
index, autovivification or source-path evaluation.

## Composed witnesses

The examples bootstrap once before localization. All subsequent lifetime
operations use maintained counters and actual radix/capture lookups.

- Two tasks initially select the same cells through the same empty view. The
  shared strong content contributes one object owner, despite two holders.
- A pre-local scalar alias edits the old cell while the local view still reads
  its temporary. The peer sees the edit, and exit restores that edited cell.
- A local object is captured by a peer. The owning task edits the second entry
  and exits before the peer's local scope. The unrelated edit and peer view
  survive; the escaped temporary stays alive. Its final alias drop destroys
  once in the releasing task's scalar context. The peer's actual weak-observer
  cell is live before that drop and reads undef afterward.
- If one task localizes and the other permanently rebinds, the saved inherited
  frame is the old base cell's sole holder. Restoration still reaches it.
- If both tasks permanently rebind with no saved frame or alias, the old base
  cell is tombstoned and its object dies despite unchanged base metadata.
  Retaining an old alias delays that destruction until the alias is dropped.

The initial concrete pool is proved coherent and aligned, and bootstrap gives
exact counters. The generic finite-schedule result is instantiated from that
valid state. These are Lean-only async constructions, introducing no Perl
probe. ARRAY-OWNERS subsequently adds a sequential array destruction comparison;
see STATUS for the current evidence totals.

## Costs and the next boundary

No operation enumerates peer owners or reconstructs the entire frame ledger.
Radix operations use the existing conditional key-path bounds. This is a
fixed-two-place construction, not an instrumented whole-command cost theorem.
Function-valued task/scope maps remain specifications without lookup or history-
retention bounds; cell length/append/access and event history remain list-backed.
Physical radix sharing/reclamation, integer/encoding costs and native races
remain separate. Logical cell death is not a native memory-reclamation proof.

Only two admitted keys are semantic entries here. Extra raw trie entries on
arbitrary inputs are outside that domain, not additional secretly counted
bindings. Scaling to arbitrary hashes needs a representation/proof for that
larger set of logical obligations, without scanning it on task switch or update.

Destruction events currently observe the releasing task's separate scalar
slot. The code restores the element view before release, but does not execute
a destructor that reads the hash or suspends inside it. That effectful join,
object generation validity, cycles and resurrection remain open.

Array elements such as `$foo[1]` and mixed paths such as `$foo[1]{bar}[2]`
remain explicit requirements. ARRAY-OWNERS now connects dense shape holders and
saved signed selectors to the counters. MIXED-OWNERS adds actual parent-cell
capture on a shared typed heap and one tagged stack under explicit permanent
container retention. Frame-only retention and teardown remain open; a generic
place tag alone does not establish those semantics.
