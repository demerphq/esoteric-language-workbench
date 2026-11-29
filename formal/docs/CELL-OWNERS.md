# Saved scalar cells, aliases and referent ownership

The ownership model now retains stable scalar-cell identities in the current
binding, saved local frames and captured aliases. The cell contains the tagged
strong/weak value. A prelocal reference can therefore edit a hidden saved cell,
and restoration recovers its current contents. This closes the selected
saved-cell alias case that a copied saved value could not represent.

This is a bounded single-context, nongraph cell layer. It has not been composed
with the complete task-relative aggregate views, the callback pool or the general
reentrant interpreter. Topic and argument source elaborations remain separate.

## Two ownership levels

`CellOwners.lean` uses a noncompacting table of optional values. A tombstoned
entry is a released cell, while an occupied cell containing undef is still a
real scalar with identity. New cell identities append; removing one never
renumbers the others. Finite IDs/reuse and a production table are not provided.

Bindings, saved frames and captured references hold cell IDs. Several such
handles can name the same scalar. That cell contributes its content's strong
object reference exactly once. A copied reference value in a distinct owner
contributes again. The bounded model represents those independent copies in an
explicit external-value list; it does not silently count each cell handle as
another object reference.

Local entry moves the original binding's cell ID into its saved frame and binds
a fresh cell. Exit restores the saved cell ID before conditionally releasing
the temporary. If an escaped alias still holds the temporary, neither its cell
nor its value is released. Dropping the final holder tombstones the cell before
releasing its content's object owner. Writing through any alias installs the
new cell content before releasing the displaced value.

## Checked invariants and execution

The `Coherent` invariant has both directions:

- Every current, saved or captured cell handle designates an occupied cell.
- Every occupied cell has at least one such holder.

The second direction prevents an unreachable strong-valued scalar from
artificially postponing destruction. A short pending-release invariant permits
only the just-released cell to be orphaned between the topology change and its
conditional release. Generic proofs establish both stable directions after
local entry/exit, capture/duplication/drop, value copy/drop and alias writes,
including arbitrary successful finite command sequences.

Separate count laws show that capturing or duplicating a cell alias adds no
object-reference value owner; localization adds only the fresh cell's content;
and a write replaces exactly the old content's ownership with the new content's
ownership. Generic restoration preserves the current contents of the saved cell,
rather than recovering a value snapshot. An escaped temporary's cell and events
remain unchanged by scope exit.

`Coherent` is a cell-topology invariant. It does not assert that every strong
object handle denotes a live generation, or that object IDs have never been
fabricated/reused. Operations accept already evaluated/admitted raw values and
already resolved scalar cells. Object allocation, a global strong-owner
invariant, implicit temporaries, write permissions and source evaluation remain
outside this layer. Destruction is still an atomic observation/retirement of a
nonresurrecting object, rather than execution of arbitrary `DESTROY` code.

## Independent observations now compared

Probe 134 captures a reference to a weak scalar before localization, edits the
hidden scalar through that reference and drops the object's last strong owner.
The destructor sees the temporary binding, and exit restores the edited text
from the original cell. This case now has an executable Lean comparison.

Probe 136 retains two aliases to one temporary scalar plus an independent
copy of its object reference. After scope exit there are two object owners,
not three. One branch drops a scalar alias and the value copy; destruction waits
for the last scalar holder. Another branch drops the value copy and overwrites
through a scalar alias; both aliases then read the replacement and destruction
occurs during the write, with the restored binding visible.

The fixture code captures the actual current binding, duplicates the stored
capture, writes through a capture lookup and reads the two captures separately.
It does not substitute literal cell IDs for the alias access path. Its small
capture stack abstracts named scalar-reference variables; it is not a source
interpreter for arbitrary lexical environments. Generic proofs also establish
coherence of the actual compared final states, including dynamically observed
output. Earlier probes remain unchanged.

## Performance and next integration

The concrete lists here are an executable specification: append, indexed access,
update, holder membership and strong counting can be linear. This checkpoint
proves ownership behavior and stable identities, not efficient refcounting or
an end-to-end constant-time operation. A production design would maintain
cell-holder counts and referent-owner transitions incrementally. It must prove
those counters agree with this ownership specification, including persistent
view sharing, rather than use host backing-pointer counts as Perl refcounts.

Weak contents use the preceding shared-generation observation rules; a cell's
physical retention does not keep a weak referent alive. The radix weak-registry
bounds remain separate from counting owners or invoking destruction. Likewise,
selecting an already retained task should change no holder; this module does
not establish the combined multi-task lifetime invariant.

The next milestone is composing these cell holders with task-private bindings,
ordinary hash/array restoration and explicit callback capture environments.
General cell-to-cell references, recursive object graphs, weak references to
scalar cells, cycles, resurrection, destructors that execute Perl, and concurrent
last-holder release remain open. ALIASES records the remaining topic/argument,
glob, slice and projection-lvalue coverage.

The subsequent CELL-POOL composition now supplies read-only ambient peer cell
holders and peer value owners to this kernel. These are excluded from local
capture/value registers, and the pool proves they enumerate actual other tasks.
The empty-ambient case retains the earlier single-context behavior. The combined
scalar-cell pool preserves global topology and prevents retirement of a referent
with remaining global owners; aggregate/callback composition and efficient
accounting for its full command set remain open. COUNTERS now refines capture,
value copying and both release paths using concrete radix counts, including
arbitrary finite mixed schedules, without global owner scans on those paths.
