# Array shapes with logical ownership

`ArrayOwners` joins signed array localization and current-shape restoration to
incremental scalar ownership. The bounded model has one admitted dense array
per fixed task. Each position is a logical scalar-cell holder; a saved local
frame retains its previous scalar identity. Cell contents contribute object
ownership once per occupied cell, independently of duplicate position handles,
peer views, saved frames and escaped aliases.

The decisive difference from a hash entry is that exit may displace a cell
other than the originally installed temporary. The implementation resolves the
saved signed selector against the current shape, restores the previous cell
there and releases the cell removed from that position. It does not blindly
release the original temporary or restore the entire old shape.

## State and invariants

Each task retains an actual `MixedPaths.ArrayView` radix root, a cached dense
shape and a stack of existing `ArrayLocal.Saved Loc` frames. The fixed array's
object identity, radix key and fallback shape are configuration. `Aligned`
requires actual radix/fallback selection to equal the cached shape and reserves
`Task.saved` for the exact ordered ledger:

```
current shape ++ saved-frame previous-cell identities
```

A frame contributes one saved holder, not another copy of the value in its
cell. Frame metadata and persistent backing do not add logical owners. The
fallback shape is nonowning metadata: live selections and saved/captured roots
justify cells. Arbitrary reset to an inherited view, new empty-view tasks and
cell-ID reuse are not provided. Only the admitted array key is modeled.

`Valid` combines alignment, exact radix ownership counters and two-way cell
coherence. Array positions may contain duplicate cell handles: the replacement
balance theorem counts each occurrence and requires no uniqueness assumption.
The fixed array container itself is retained outside object-graph teardown;
its parent references, allocation and final container destruction are not
modeled by scalar-cell coherence.

The identity bridges reuse `MixedPaths.shape` and the existing
`ArrayLocal.restore` operation under explicit key/base and resolved-index
conditions. They do not identify the older typed `Datum` heap with the
strong/weak payload heap or provide a mixed-path source evaluator.

## Actual operations

Entry resolves the signed selector through the actual current shape and reads
its selected cell. It appends a fresh scalar, substitutes that identity into
the selected position and pushes the old cell into a saved frame. The old
position holder transfers to saved state. Only the fresh holder and its strong
content, if any, are added to the counters.

Exit prechecks the saved selector against the current length and reads the
actual displaced cell. It installs the saved identity, pops the frame and then
releases that displaced holder through the verified counter path. If the saved
and displaced identities coincide, exactly one duplicate occurrence disappears;
a still-held cell is not tombstoned. The temporary may remain elsewhere in the
shape even without an escaped alias.

Tail `push` allocates one fresh scalar and adds its holder/content ownership.
Void-context `shift` removes the current head and releases its holder; on an
empty shape it leaves state unchanged. Returning a shifted reference value
requires ownership transfer into the result, and is outside this operation.
Restricted scalar capture, copy, write and drop operations preserve the protected
ledger. Raw scalar entry/leave is unavailable. Output is an explicit event.

Every successful supported step and arbitrary finite task schedule preserves
`Valid`. Release of an actual displaced cell refines the scanning scalar
kernel with its pending-topology proof. This is invariant preservation and
selected release refinement, not a full Perl/provider bisimulation.

An out-of-range restoration returns `none` before constructing the replacement
or releasing a cell. This denotes an unsupported model transition, not Perl's
behavior or an exception policy. Extending/shrinking restoration, holes, splice,
whole-array localization and magical/tied arrays remain open. A failed pure
Option run contains neither prior events nor diagnostics and is not a native
rollback proof.

## Observable checks

Independent ordinary Perl probe 137 and the native Lean executable agree on:

```
inside D(c) outside=a,t,b,d D(t) after
D(s) shifted restored=a
positive-inside D(c) positive-outside=t,b D(t) positive-after
```

The first case begins with `[a,b,c]`, localizes `[-2]` to object `t`, and pushes
`d`. Exit restores saved `b` at the current `[-2]` position, displacing and
destroying `c`. The shape is now `[a,t,b,d]`: its position still holds the
temporary cell, whose strong value keeps `t` alive until a later ordinary
overwrite through that selected cell.
The actual captured weak observer of `c` is live before exit and undef afterward.
The second case localizes `[0]` to `s`, then discards the head in void context.
It destroys `s` before the inside marker; the frame retains the previous cell,
not the temporary. Exit restores `[a]` using the current shape.
The third case directly localizes `[1]`, then shifts `[a,t,c]` to `[t,c]`.
Restoring current position 1 produces `[t,b]` and destroys `c`; `t` again
survives until an ordinary overwrite. Both positive and negative selectors
therefore exercise displaced-cell destruction independently of the temporary.

A two-task construction starts from the preceding proven coherent shared pool.
One task localizes, pushes, exits and shifts while its peer keeps its original
shape and an escaped temporary alias. Dropping the array position does not
retire that object prematurely. The final peer alias drop destroys once in
that peer's scalar context and expires its actual stored weak observer.
Initial sequential and peer pools satisfy the generic invariants.

This array checkpoint added probe 137 and its native comparison. MIXED-OWNERS
subsequently adds probe 138 and observation-only 139; see STATUS for current
totals. These remain selected sequential elaborations plus Lean-only async
constructions, not observations of a built-in Perl async runtime.

## Costs and next integration

Counter changes touch only the fresh or removed holder and its content owner;
no peer-owner enumeration occurs. Dense shape replacement, length, append and
ledger reconstruction traverse the current shape. The saved-frame tail is
reused via a length-indexed drop, not mapped again; this still incurs shape
traversal. Shape/radix construction is hoisted into the installed Scope value,
but function-valued task maps have no native lookup or retention bound. Cell
storage and event history remain lists. These are explicit specification costs,
not an efficient persistent sequence or a whole-command latency theorem.

MIXED-OWNERS now supplies a shared typed scalar heap and actual mixed-path
capture for `local $foo[1]{bar}[2]`, with one tagged stack and a proof-only root
ledger. Its fixed containers are explicitly retained by permanent strong aliases.
Frame-only container lifetime and teardown are the next checkpoint, alongside
eventual integration of this module's push/shift operations. Full
container reachability, recursive destruction, cycles, resurrection and native
parallel weak/release races remain separate obligations.
