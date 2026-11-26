# Mixed paths and array-element localization

The next target after ordinary hashes is:

```perl
my %foo = (bar => [{baz => [1,2,3]}]);
{
    local $foo{bar}[0]{baz} = {a => "b"};
    unshift @{$foo{bar}}, {baz => [9]};
}
```

This localizes an entry in the hash reached through the array. By contrast,
`local $foo{bar}[0]` localizes an element of the array itself. The restoration
rules differ, and a single fixed `(array ID, old numeric index)` overlay is
insufficient for both.

## One authoritative array provider

`MixedPaths` adds a dense shape provider. A shape is a list of **scalar-cell
handles**, not copied scalar values. A task's persistent radix array view maps
an array identity to its current shape, falling back to an explicit base shape.
`some []` is an empty array; `none` inherits the base. Reads resolve a signed
selector against the selected shape and dereference the resulting cell in the
current shared cell heap.

Mixed `hash` and `array` hops use tagged values and current views. Wrong-kind
hops and invalid indices return `none`. The old `Heap.arrays` datum-list field
is not consulted by this provider; it is deliberately empty in the new examples.
Hash access remains through the current entry view.

The allocation invariant now includes every cell in the base array shapes and
raw array-view shapes, as well as the existing base/hash-view/hash-frame and
captured roots. Allocating another scalar cannot collide with a cell reachable
only through an array shape. Updating a shape requires bounded cell handles.

## A hash target reached through an array

For `$foo{bar}[0]{baz}`, successful mixed traversal captures the final hash
identity and key. Hash restoration does not traverse the parent path again.
Probe 123 changes the array topology with `unshift`: index zero then reaches a
new hash. The captured original hash sees the temporary `{a => 'b'}` and later
regains its original `[1,2,3]`; the new source path keeps its `[9]`.

The generic mixed-path restoration theorem quantifies over modeled core hash
edits. The separate `hash_exit_keeps_arbitrary_current_shape` theorem preserves
any current array provider during hash cleanup, irrespective of its history.
The concrete topology-changing example links those behaviors. It allocates
new scalar cells dynamically; aggregate objects themselves are fixture
allocations, not a proved general aggregate allocator.

## An array target uses its current shape on exit

`ArrayScopes` gives array-entry frames three fields: the captured array identity,
the signed selector and the previous scalar-cell handle. Entry resolves the
selector, allocates and initializes a fresh temporary scalar, replaces that
position in the current shape and records the frame. Exit resolves the saved
selector against the captured array's **current length** and reinstalls the
saved cell at the resulting position.

The universal laws allow arbitrary current dense shapes for which the saved
selector resolves in range. Restoration changes only the current selected
position, preserves other positions and keeps the entire current core heap,
cell supply and hash scopes. It does not restore an old whole-array snapshot.
Frames containing removed cells are allocation roots in their own right.
Entry, successful exit, bounded shape changes, scalar allocation, checked
array-cell capture and captured-cell writes preserve allocation bounds.

Probe 124 demonstrates why rebasing matters:

```text
inside:head,a,temp,c,tail:old+:temp
after:head,a,temp,old+,tail:old+:temp
escaped:head,a,temp+,old+,tail
```

It starts with `('a','old','c')`, localizes `[-2]`, captures old and temporary
cell references, adds a head and tail, then writes through the old reference.
At exit, `-2` now selects a different position. The saved old cell returns there,
while the temporary remains at another position. A write through the escaped
temporary after exit therefore changes that visible element too. A fixed-old-
index restoration has a checked counterexample. The model's complete example
pipeline preserves the extended allocation invariant.

## Cost and compatibility boundaries

Retained continuations can hold both hash and array roots. The generic selector
proof preserves the entire retained record without walking either view. This
is a handle/RAM construction, not a native scheduler benchmark or proof about
reclamation latency.

The shape list is a semantic sequence, not an efficient array implementation.
With this representation, computing length traverses the shape, `getAt` walks
an index prefix and `replace` rebuilds a prefix. List growth and rendering also
have their own costs. The hash-only depth/key-width bound does not apply to
mixed array hops. A cached-length persistent sequence and its access/update
bounds remain a separate implementation/refinement obligation.

The array provider currently has a fixed base and writes explicit shape
overrides. Even an entry/exit with no body edits can leave an override equal to
the original shape. This can retain shapes and hide subsequent base-shape
changes. It does not have the hash provider's future-base inheritance or
sparse-retention guarantee. All modeled structural changes use the provider;
concurrent base mutation and tighter retention require a further policy and
representation proof.

Only existing dense entries and in-range restoration are covered. Holes,
extension, deletion/existence distinctions, out-of-range shrink restoration,
splice semantics and autovivification are not established by these laws.
Unsupported resolution returns `none`, not an asserted Perl result.

The original hash and array kernels retain separate stacks as building blocks.
`UnifiedScopes` now composes their ordinary-entry operations with one tagged
stack and proves heterogeneous partial/complete restoration order across
suspension; see UNWIND. Effectful callbacks and source handler/cancellation
delivery still need integration. The earlier shared-supply pool proof covers hash
roots; it has not yet been extended to every peer array view and saved array
frame. The mixed/array allocation results are conditional on their explicitly
modeled roots. Source evaluation order and a full Perl elaborator remain open.
