# Mixed-path capture on a shared owned heap

`MixedOwners` now executes a bounded `local $foo[1]{bar}[2]` through actual
parent cells on one strong/weak scalar heap. Hash and array access use the
selected task's radix views. One tagged restoration stack captures the final
container identity and selector. Rebinding an ancestor changes future lookup,
but cleanup restores the captured original array and preserves the other
arrays' shapes. Probe 138 separately checks its replacement values stay `x,y,z`.

The important bound is explicit: the five admitted containers are retained by
protected independent strong aliases. Their initially live registry bits are
proved to stay live through supported operations. Frame-only container retention
and container teardown remain a separate obligation, demonstrated by probe 139.

## Actual path resolution

The fixed typed catalog contains three ARRAY identities (root, original and
replacement) and two HASH identities, each with the admitted `bar` entry.
The configuration maps those typed identities injectively to complete
index/generation handles. Each parent hop selects a scalar through the current
radix hash view or dense array shape, reads its current shared contents, checks
registry liveness and classifies the full handle. Wrong kinds, stale generations
and unadmitted handles return no supported transition. Live weak parent values
can also resolve through the catalog.

The catalog is a bounded type/identity map, not a general allocator, a proof
that only one generation per physical slot can be live, or an account of every
Perl reference kind. Unknown reference handles may name other real Perl objects;
they are outside this admitted catalog rather than necessarily noncontainers.
Tracked payload objects are admitted symbolic handles, not objects freshly
allocated by this machine.

`enterPathArray` follows the supplied parents once and captures the final ARRAY
identity and signed selector in its frame. A hash frame captures its HASH identity,
raw override and previous scalar. No cleanup step re-evaluates the source path.
`scalar_keeps_all_container_views_and_frames` proves that a scalar parent write
leaves those captured frames and views unchanged.

## One stack and one ownership account

A task has hash and array radix roots plus one `List Frame` containing both
hash and array restorations. A frame contributes its saved scalar cell once.
Current entries and array positions contribute once per canonical container
position in each admitted task view, not once per incoming source path or
container alias. Each occupied scalar cell still contributes its strong content
only once to object ownership. Physical radix/list sharing adds no logical
owners.

The runtime core keeps `Task.saved = []`. `bindings`, `roots` and `erase` build
the flattened scalar ledger only in the proof projection. One-time bootstrap
counts that projected state, then retains only the two counter tables in the
runtime state. Bootstrapping the empty raw ledger would omit aggregate owners.

`OwnerProjection` proves whole-Option commuting equalities for fast release
and restricted scalar steps. The equalities preserve counters, cells, events,
registry and failure. Structural operations update the actual view/stack first;
the release proof then uses the **new** projected roots. Point operations never
call `bindings`, `roots` or `erase`, and never rebuild the aggregate ledger.

The protected external aliases are actual strong value occurrences in the
specification, not an uncounted promise that metadata retains containers. The
restricted scalar API supports capture, write and capture drop; it cannot pop
those aliases or use raw scalar entry/leave. The runtime preserves their storage.
A positive remaining global count preserves the input registry bit, and the
initially-live condition is checked separately.

## Checked operational result

Hash/array entry derives its ownership delta from actual selected cells and
point updates. The previous current holder moves into the saved frame, and a
fresh cell adds one holder plus its content owner. Exit installs the saved raw
hash entry or restores the saved scalar at the captured array's current signed
selector, pops the head and releases the actual displaced holder. Older and
peer frames stay in their own task state.

Every successful supported step and finite task schedule preserves `Valid`:
exact counters and two-way cell coherence on the projection, protected runtime
metadata, catalog liveness and saved hash raw/resolved correspondence.
`Restorable` does not assert that every array selector is in range; unsupported
restoration can return `none`. A failed Option computation is not Perl exception
semantics or rollback of prior effects.

The stronger actual-success theorem
`successful_array_leave_restores_the_captured_container` proves that the
captured ARRAY's current selector position selects the saved cell, its hash
view and other ARRAY shapes are unchanged, and precisely one frame is popped.
It quantifies over the supplied current state, independently of how ancestors
were rebound. Together with coherence, the restored cell remains occupied.
Unchanged shapes mean unchanged selected cell identities, not complete value
isolation: weak observations can change when cleanup destroys their referent.
This is an operational postcondition, not a whole-Perl source bisimulation or
an interpreter for arbitrary destructor code.

## Executable observations

Independent pure-Perl probe 138 and the native model executable agree exactly:

```
inside old=a,b,t new=x,y,z restored old=a,b,c new=x,y,z D(t) weak=gone
D(c) nested=x,y,n D(n) inner-restored=x,y,z hash-restored=a,b,done
```

The program localizes the mixed path, captures its temporary scalar, seeds a
weak observer through that capture, and replaces `$foo[1]`. The original array
restores `c`; future lookup reaches the new array. The escaped temporary survives
exit and dies on final alias release, after which its actual weak observer reads
undef. Nested hash and array locals then restore in one LIFO order. Text output
comes from current selected heap cells and recorded destruction events.

The source uses `builtin::weaken`. The model's direct weak store elaborates a
copy followed by weakening while another strong owner remains. It is not a
general builtin or expression-evaluation proof. The initial projected pool is
proved coherent and its counters are initialized exactly.

A two-task construction enters different locals in the same original array,
shares one temporary scalar, and changes a shared parent. Each task's pending
frame still targets the original ARRAY, while future path lookup selects the
replacement. One task exits before the other without reinstalling a global view.
The peer alias retains the first temporary after both scopes restore; its final
release destroys in that peer's scalar context and expires the stored weak
observer. The peer initial state also satisfies the generic invariants.

Probe 139 deliberately removes the permanent-alias assumption:

```
inside=temp D(old) after=gone/new
```

No explicit strong alias to the old array remains after ancestor rebinding.
The weak observer reads it inside the scope; its later destructor reads the
restored `old`, and the observer is undef after exit. This establishes visible
lifetime ordering, not Perl's internal retention mechanism or reference count.
The pinned model does not prove that behavior and must not be reported as doing
so. A separate `TargetLifetime` component now checks a text-array lifecycle
projection, with explicit last-parent removal as input; see TARGET-LIFETIME.
ParentRelease subsequently joins actual root/hash-bar teardown to that component
and now supplies the 139 comparison; see PARENT-RELEASE. This general mixed
task-view executor still requires that integration.

The current inventory contains 45 live observations and 32 executable comparisons;
probe 139 is compared through the separate parent-triggered lifecycle projection.
Async schedules are model constructions,
not observations from a built-in Perl async runtime.

## Costs and next work

Counter bookkeeping touches only the fresh/displaced holder and its value owner.
Hash/array view changes use radix paths; typed classification scans five complete
handles per parent hop in this fixed catalog. Dense shape indexing/replacement,
cell lookup/append and event history remain list-backed. Task/scope maps remain
function-valued specifications with no native lookup or retention bound. Proof
projection work is not runtime update work, but no whole-command latency,
reclamation, finite-ID allocator or parallel weak-upgrade theorem follows.

The separate lifecycle component makes a restoration frame own its target
container and releases that ownership after restoration. The next integration
must account for parent-to-child release, container-to-element ownership and
teardown on this same mixed heap. Cycles,
resurrection, arbitrary DESTROY callbacks, native races, broader hash/array
operations and general source evaluation remain open. Existing standalone array
push/shift proofs have not yet been joined to this mixed executor.
