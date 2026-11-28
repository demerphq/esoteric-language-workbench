# Alias families the core must distinguish

The user's aliasing requirements include topic aliases, argument aliases and
the broader Perl alias family. These must remain explicit compatibility work;
ordinary scalar copies cannot stand in for all of them. The existing stable
cell/binding distinction is relevant, but it is not a blanket implementation
proof for every construct below.

| Family | Shared identity or transition to preserve | Current evidence |
|---|---|---|
| `for`, `map`, `grep` topic `$_` | Topic can name the source scalar cell; dynamic topic binding is separate from its contents and the prior topic binding | Probe 132: mutation through the topic changes source elements; `local $_` redirects the topic while captured source-cell references remain on the original; the outer topic restores |
| Traditional `@_` elements | Argument positions alias caller cells, including repeated arguments sharing one cell | Probe 133: two positions alias one caller; localizing one position leaves the other on the caller; saved/temporary references remain distinct |
| Assignment to whole `@_` | Replaces argument slots and breaks their aliases, without assigning to caller arguments | Probe 133; public `perlsub` contract |
| Captured scalar/element references | Retain the original scalar-cell identity rather than following later binding redirection | Earlier 001/113/119-124 models and probes; 132-134 extend observations |
| A reference to a scalar before `local` | Can edit the saved scalar while its dynamic name is rebound | Probe 134 now has a bounded stable-cell comparison; captured writes restore current cell contents, not a copied value |
| Aliases to an aggregate object | Reach the same object identity through the current task's binding/shape view | Existing hash/array constructions; traversal, iteration and all source access paths remain incomplete |
| Whole globs and individual glob slots | Whole-symbol aliasing and selected scalar/array/hash/code slots are different operations | Probe 105 observes the distinction; complete providers/cache mediation remain open |
| Array/hash elements and slices used as argument/iteration lvalues | Must preserve selected cell identity, evaluation order and absence behavior; aggregate aliases and already captured element aliases differ | Public contracts and existing selected-element probes; full slice/list elaboration and delayed creation remain open |
| Explicit `refaliasing` constructs | Rebind a variable/slot to a referenced target, with feature-specific restrictions | Public syntax documented; no dedicated executable model yet |
| Lvalue subroutines and builtin lvalues such as `substr`, `vec`, `pos` | May represent an assignable projection or provider rather than a plain whole-cell alias | Coverage obligation; do not assume these can all be localized |
| Sort comparator `$a`/`$b` and other implicit aliases | Need an explicit binding/access contract for their execution context | Coverage obligation; no sort-comparator alias model yet |
| Read-only arguments, signature parameters and ordinary list/value copies | Write restrictions or value-copy semantics differ from writable argument aliases | Public `perlsub` distinguishes traditional `@_` aliases from signature copies; broader cases not yet modeled |

Probes 132-133 remain observations for topic and argument constructs. Probe 134
now compares the bounded CellOwners execution through actual captured-cell
accesses. These are selected cell/binding laws and explicit fixture elaborations,
not a general source-to-runtime alias theorem.
The installed public Perl 5.44 `perlsub` and `perlsyn` POD were consulted; no
implementation internals were inspected.

## Consequences for ownership and async execution

The core needs to distinguish a handle to a scalar cell from a copied reference
value inside a different scalar cell. Two argument aliases to one scalar retain
that cell; they do not automatically create two separate object-reference values.
Copying an object reference into a fresh scalar does create another strong value
owner. Cell lifetime must keep the reference value it contains alive, including
when only saved local state or an escaped alias retains the cell.

A saved weak scalar makes this distinction observable. Probe 134 captures a
reference to the original scalar, localizes its dynamic name, writes a new text
value through the captured reference and drops the object's last strong owner.
The destructor sees the temporary binding. Exit restores the edited original
cell as text. A raw saved-value snapshot cannot establish that behavior. The later CellOwners
layer now preserves it using stable saved-cell IDs and tagged cell contents.

Task-relative views must mediate operations that resolve a place dynamically,
while an already established direct cell alias must retain its identity.
Source evaluation decides which kind of handle is captured and when. Iteration,
argument passing, reference capture, projection lvalues and symbol slots need
individual elaborations and write-permission checks. Suspension must retain
those handles and ownership roles without copying their scalar values or
recreating the aliases on resume.

CELL-OWNERS now supplies the bounded stable-cell layer with tagged strong/weak
contents and a two-way holder invariant. The next integration milestone is its
composition with task-private aggregate views and explicit callback capture
environments. The weak-registry result in WEAK-SLOTS supplies the separate
shared-liveness observation rule.
