# Escaped bar cells and container teardown

An escaped reference to a hash entry retains its scalar cell, rather than the
containing hash. The cell's strong array value remains an owner after the hash
has died. `AliasedParent` joins that distinction to element localization and
frame-owned array lifetime.

The old `ParentRelease` executor remains the alias-free reference. Its verified
assignment and hash-release preparation stages are shared with the successor.
The successor adds optional hash membership, occupied scalar storage, captured
cell IDs and an incremental cell-holder counter. One singleton typed cell ID
is admitted; there is no allocator, identity reuse or general cell-address map.

## Three levels of ownership

```
hash entry -> scalar cell -> array object -> element cells
                 ^              ^
           escaped aliases   local frames
```

The hash entry and captured references retain the same scalar-cell identity.
The occupied strong value inside that cell contributes exactly one array
owner, independently of the number of aliases retaining the cell. Frame target
holds are separate array owners. Neither catalog metadata nor physical backing
adds a logical owner.

The checked cell-holder equation is:

```
bar-cell holders = hash membership occurrence + captured-cell occurrences
```

Hash destruction retires its own weak identity, removes hash membership and
releases just that membership's cell holder. If another holder remains, storage
and its strong array value remain intact. The target's parent bit now means an
occupied strong bar-cell value, including a cell retained outside the hash.
It does not mean that the containing hash is alive.

When the final scalar-cell holder disappears, the runtime loads the actual old
value, tombstones the cell and passes that detached value to the array-release
handler. Only that handler decrements array ownership. If a local frame is
still pending, it retains the array until restoration; otherwise the array
can be destroyed immediately and the weak observer expires.

## Shared detachment and checked invariants

`HolderDetach` factors the substantive common operation: decrement once, load
and apply the supplied erase policy on final release, return the actual detached payload. A successful
nonfinal drop returns no payload and leaves storage intact. Missing final cell
storage or a zero counter fails. Successful detachment has exactly one counter
decrement, and returns a payload exactly at the one-to-zero transition.
The generic theorem returns `erase storage cell`; it does not prove that an
arbitrary caller's erase/load policies implement a tombstone. The scalar-table
and singleton-bar instantiations explicitly erase their occupied cell.

`CellDetachBridge` proves equality of the whole Option result between the
factored operation plus scalar value dispatch and the existing scalar release
kernel, for arbitrary admitted kernel inputs. This includes complete state
and failure results. The scalar caller retains its scalar destructor context;
the array caller uses its actual restored-element observation. No second holder
decrement or copied scalar-slot destructor is inserted into the array path.
The existing scalar implementation remains the reference implementation.

From a valid state, every finite successful alias-aware program preserves:

- Exact radix cell-holder counts from membership and captured occurrences.
- Bar-cell occupancy exactly when its holder count is positive.
- Agreement between the target owner bit and the actual occupied strong value.
- The target's exact owner count, dedicated text-arena occupancy, shape presence
  and weak-registry liveness.

These are the explicit fields of `AliasedParent.Valid`. A separate generic
finite-run theorem preserves the old hash's exact owner count, using the shared
preparation counter laws and preservation of owner metadata through cell/target
cleanup. The checked initial-program theorem conjoins both results: supported
successful programs preserve hash, scalar-cell and array ownership accounting.
This is not complete arbitrary-graph validity; source access authority and
task-view graphs are separate obligations.

The successor's eight alias-free Boolean control scenarios project to the
**complete** parent states of the reference executor, including cell functions,
registry functions, counters and events. This is a finite family of executable
state equalities, not a universal refinement for all alias-free programs or
all unsupported failures.

## Source evidence and discriminating controls

Probe 141 is now an executable snapshot comparison:

```
inside=-A:temp/new after=-A:old/new released=--:-/new
```

The hash is gone while the array remains readable and is later restored. Only
dropping the last scalar-cell alias lets the array die. As in probe 140, these
unblessed snapshots do not compare a visible destructor trace.

Probe 142 uses a blessed array and directly reads through the saved scalar-cell
reference after the hash dies. It checks both release orders and duplication:

```
early inside=temp dropped=temp D(old) restored=gone final=gone/new
late inside=temp restored=old D(old) final=gone/new
duplicate inside=temp remaining=temp restored=old D(old) final=gone/new
before-hash saved=old inside=temp D(old) final=gone/new
```

The model reads through an actual captured cell ID, loads its occupied strong
value, validates the target handle/current liveness and then reads the current
array shape and element heap. It does not substitute a known array ID for the
escaped reference. Duplicating the alias increases cell holders without adding
an array-value owner. A remaining alias works after another alias is dropped.
The Perl duplicate fixture drops the original named reference and keeps the
duplicate; the model's LIFO capture list pops the duplicate first. Both retain
the same read-only singleton cell ID, so holder counts and subsequent reads
correspond. No named-register protocol or writable-alias correspondence is
claimed by that fixture.
Dropping the cell before the frame leaves preserves the temporary array through
that frame; destruction later observes the restored `old` value.
The renderer includes every event interval between printed observations,
including events before the first inside read and during an early alias drop.

Additional checked controls reject missing/out-of-range captured accesses,
wrong-generation values, recapture or localization through a dead old hash,
and empty/double drops. A model Option failure denotes an unsupported command
or absent modeled register; it is not a Perl exception promise. Captures cannot
resurrect the old hash's missing entry.

## Remaining integration and costs

The bar-cell contents are read-only until final detachment. Writes through an
escaped bar alias, copied independent array-reference values, weak bar contents,
arbitrary cell IDs, additional entries, cycles and resurrection remain open.
Replacement objects are retained read-only fixture data. Final weak retirement
and array-child detachment remain one atomic result; no callbacks between them
or native weak-upgrade/last-owner races are modeled.

Cell, hash and target counters use concrete radix tables. The runtime releases
the displaced holder and, on final detachment, its one content value; it does
not enumerate peer holders to decide final release. Captured registers and
array shapes remain lists, map/registry functions lack native retention bounds,
and final child teardown has work proportional to its admitted children.
No whole-program latency or native parallel performance theorem follows.

CapturedWrites now composes writable escaped-cell contents and independent
copied values; see WRITABLE-ALIASES. TargetLifetime's owner equation includes
its new default-empty copied-value registers. The base commands described here
remain the capture/parent/cleanup component, and its detachment policy now accepts
plain/non-target payloads without decrementing the tracked array.
The next composition is task-private container views: every retained view must
contribute its actual logical child holders. The earlier mixed-view proofs
supply components; they are not automatically a combined graph theorem.
