# What the formal study tells us to build

The study provides an architecture for a Perl core with cheap suspension
and expressive `local`. This document translates checked results into candidate
implementation decisions. It is a design blueprint, not authorization to resume
the paused Rust project, and not a claim of complete Perl compatibility.

## Runtime shape

A shared heap contains scalar cells and aggregate objects with stable logical
identities. A task contains the current binding/shape view roots, VM control,
call boundaries, restoration frames and in-flight provider state. Suspending a
task retains that bundle. Resuming selects its existing handles.

Package slots alone are insufficient. Aggregate operations must resolve a
canonical place from object identity and selector, then consult the current
task's view. An alias to a hash uses the same object identity. A captured
reference to an element identifies its scalar cell directly. Keeping these
identities separate preserves useful Perl reference semantics without taking a
snapshot of all reachable values.

Persistent radix binding views are a checked candidate representation. Updates
share unaffected branches; switching does not compare two views. This supports
many different local bindings without a heap-wide scan per switch. Actual
handle encoding, interning, allocation and reclamation still need engineering
and cost validation.

## Candidate representation: a contextual-view flag

Task-dependent storage need not be implemented as another kind of magic or tie.
A hash or array can retain its stable identity and existing magic metadata while
an independent storage-mode flag selects ordinary storage or an admitted task's
view. Ordinary containers keep a direct storage path; containers needing divergent
bindings use context-dependent storage. Existing magic still follows its provider
protocol in the selected task context. Its side effects are not automatically
virtualized by this representation change.

Promotion can happen when divergent views become necessary. It must preserve
existing element-cell identities as well as the aggregate identity: a scalar
reference captured before promotion must still address that original cell.
Scope entry/exit
updates the affected view and restoration records; switching selects retained
task state without replaying magic callbacks. Demotion is optional and requires
checking retained views, saved frames and ownership: an empty cleanup stack alone
does not prove that all structural views have converged. Cached view selection
also needs valid context and mutation guards.

This is an implementation candidate, not a new proved backend or measured fast
path. Unflagged access still pays a flag check unless it can be eliminated or
amortized; contextual array/hash storage costs require measurement. The design
separates storage selection from magic dispatch without claiming their semantic
interaction is already resolved for every provider.

## VM execution and scope exit

Local entry saves a binding restoration obligation, then installs a temporary
binding. For tied entry, the checked protocol arms cleanup before installation
can dispatch a callback; installation failure still leaves cleanup pending.
Restoration uses current state. It must not roll back unrelated mutations or
replace the heap with an entry-time snapshot.

The VM needs explicit call-return boundaries and restoration frames. A callback
can create ordinary locals, call another callback, suspend, and catch its error
after its locals restore. An older outer cleanup cannot run until that callback
has finished. Ordinary restoration and effectful providers must share one
logical dynamic order, including nested call-owned scopes. The current adapter
represents the inner order inside callback control; a production layout may
flatten it or use linked segments if it preserves those boundaries.

Exception handling and cancellation must operate on this retained control
state. Reissuing callbacks after suspension is observable and incorrect.
Restoration can itself suspend, mutate state or fail. The final failure can
come from an older cleanup, while earlier mutations remain observable.

## Container APIs and memory lifetime

Hash binding access and captured-cell access are distinct operations. Array
restoration additionally needs the saved array identity and signed selector;
a negative selector may refer to a different position after growth. A single
fixed-index overlay cannot implement all observed array behavior.

Every root in a suspended task matters, including saved frames, captured
references and active callback code. The shared allocation model
protects ordinary task roots and older cell contents. Effectful cleanup now
joins a shared pool under explicit provider contracts, with a checked
first-order return environment retaining the only reference to a cell. Every
resume uses the current heap and frontier; replaying a suspension-time snapshot
can erase peer allocations. General reentrant closures still need complete
capture descriptors and provider contracts; see CALLBACK-ROOTS.
Perl-compatible deterministic destruction is required. Refcount-compatible
logical strong ownership is the baseline; weak references do not add owners.
A checked bounded ledger transfers saved local ownership, counts escaped value
aliases and records destruction after binding restoration. Weak references remain
visible inside the observed nonresurrecting destructor and clear afterward.
See LIFETIME for the direct-owner model and its integration limits. Backing
storage counts need not equal logical ownership, and deferred reclamation must
preserve observable destruction timing. General destructor execution, object
graphs, cycles, resurrection and concurrent last-owner release remain open.

## Async semantics still to choose

The current candidate isolates structural binding/shape views between tasks
while permitting shared scalar contents through references. That policy is an
extension proposal; sequential Perl cannot determine the answer to concurrent
structural edits. Task spawn/inheritance, mutable ownership transfer, generator
parentage, cancellation and external effects need explicit contracts.

The cheap-switch result concerns selection of already retained task roots.
Real restoration work is charged at scope exit. Allocation, persistent arrays,
reclamation, task-table lookup and native parallel synchronization require
separate bounds and measurements. Dropping the last owner must not secretly
turn a claimed constant-work switch into an unbounded traversal.

## Next useful decisions

Connect explicit reentrant capture environments to logical ownership and
provider root contracts, then finish the reentrant tied-local save/arm/install
boundary. Then
assess a small integrated runtime experiment for task
switching, array representation and memory retention. That experiment should
measure costs and complexity against this blueprint; adding theorem counts
alone will not settle those engineering questions. Keep the remaining Perl
coverage audit visible, and formalize further cases when they challenge an
architectural choice or a required compatibility claim.

Persistent-view sharing must preserve logical owner transitions without treating
every backing pointer as another Perl reference. Efficient ownership accounting
for view snapshots and last-owner teardown is still a design/proof obligation;
radix path bounds do not discharge it. Merely switching an already retained task
changes no ownership. Saved weak values need invalidation even while hidden in
local frames, as probe 131 shows. Destructor calls also need their own error
boundary rather than blindly adopting ordinary tied-callback error propagation.

The saved-value weak slice now resolves generation-tagged handles against a
shared current registry. Its concrete radix-table retirement refines eager weak
clearing for arbitrarily many saved slots while visiting at most two index-key
paths. Saved weak payloads need not be rewritten on object death. Publication
requires fresh generation selection, and weak reads must not use private stale
registry snapshots. Last-owner detection and native synchronization remain
separate from that registry bound; see WEAK-SLOTS.

Topic and argument aliases must preserve scalar-cell identity as well as
reference-value ownership. Probe 133 shows localizing one of two argument aliases
leaves the other on the caller cell; assigning whole @_ then breaks those
aliases. Probe 134 shows a prelocal scalar reference can edit the saved weak
cell. The value-only weak frame cannot represent that edit. CellOwners now preserves
it in a bounded stable-cell layer with tagged contents. Integration with task
views and callback ownership remains the next boundary. ALIASES records
the broader audit without claiming all families implemented.

Cell ownership and referent ownership now have a checked two-level scalar slice.
Saved frames and captured aliases hold cell IDs; each occupied cell contributes
its reference value once, while independent value copies contribute separately.
The invariant excludes both dangling handles and orphan strong-valued cells.
This avoids two distinct errors: premature destruction when an alias survives,
and delayed destruction caused by unreachable occupied cells. The next runtime
representation must maintain those counts incrementally and compose them with
task-relative views; the current list-backed specification does not prove those
costs or the combined async lifetime invariant.

The scalar-cell ownership layer now has a fixed finite shared task-pool
construction. Each snapshot uses current shared cells and weak liveness, private
control roots and read-only peer holder/value summaries. It counts cell contents
once globally and independent values separately; a positive remaining global
owner count prevents retirement. A topology-only negative control still destroys
prematurely when peer value owners are omitted, so cell root safety alone is
insufficient.

The candidate async destructor policy runs final release in the logical task
that performs it, with that task's current binding view; migration must not turn
this into worker-local context. Two task choices and the peer's subsequent weak
observation are checked as atomic constructions, not a complete destructor
interpreter. Selection itself performs no ownership changes. Peer summary folds
are specification costs. See CELL-POOL for that reference semantics.

Capture and independent-value release now have an incremental radix refinement.
The runtime release path consults separate holder/object tables, with no peer
fold. Last-cell release removes the cell's content owner exactly once; last-value
release observes destruction in the executing task and retires weak liveness.
Both release orders and arbitrary finite supported schedules agree with the
reference model. Selection reuses both tables unchanged. This is evidence that
retained aliases need not force a global owner scan at every release.

Capture and value-copy acquisition now preserve the same invariant and compose
with release across arbitrary finite supported schedules. Copying uses current
shared liveness: live weak contents strengthen, expired contents yield undef
without reviving the referent. This is a serial atomic-step model, not a native
weak-upgrade synchronization protocol. Capturing a cell adds no content owner.

Writes and local entry/exit now maintain the same counters. Replacement
acquires the new content before releasing the old, avoiding transient death
on self-assignment. Entry transfers the old current holder into saved state
without duplicating value ownership; exit restores the saved identity before
releasing the temporary. Peer-held temporaries survive that release, and a
restored weak binding is still weak inside the final destruction observation.
All finite schedules in the bounded scalar command language refine the
reference model with exact counters. A positive remaining counter prevents
retirement; source access authority and strong-generation validity are separate.

The element-view join now accounts for two current entry obligations per task
plus saved-frame cell identities. Actual radix resolution must agree with an
exact ordered scalar ledger. Fixed base metadata is nonowning: a saved inherited
frame keeps its cell alive, but metadata alone cannot pin it after every task
permanently rebinds and all aliases disappear. Shared physical nodes and repeated
logical selections have different ownership consequences. Restoring one key in
the current view preserves unrelated edits and peer control views.

This is a bounded identity/lifetime join. It uses concrete current-location
pairs and restricted scalar operations to protect the adapter's ledger. It
does not compose the old typed-aggregate heap, array shapes, mixed paths or
effectful destructors. Structural rebind is a model primitive, not ordinary
Perl assignment through a selected scalar; the latter preserves alias identity.
See ELEMENT-OWNERS for the universal invariants and composed witnesses.

Dense array shapes now have their own ownership join. Saved frames retain the
previous cell; current positions retain the cells selected by the task's radix
shape. Exit rebases the saved signed selector and releases the cell displaced
there, which can differ from the original temporary. Tail growth can leave
that temporary in the array while unwind destroys a different object. Void
shift can instead destroy the temporary before exit. These timings agree with
ordinary Perl probe 137. Lists still make shape/ledger updates linear in shape
length; no native persistent-sequence bound follows. See ARRAY-OWNERS.

Mixed-path capture now operates on one shared strong/weak scalar heap and one
tagged hash/array stack. Each parent hop reads current cells and validates its
typed full handle; the frame captures the final array and selector once. Scalar
ancestor writes cannot retarget it. Actual successful cleanup restores that
array, preserves other arrays and the hash view, and pops the head. Native
probe 138 and a two-task example exercise the combined path and ownership.

The mixed runtime also removes the flattened aggregate ledger from point
execution. A whole-result commuting proof lets views/frames supply scalar roots
only to the specification projection. Counted initialization must use that
projection once, not the empty raw saved list. Canonical container positions
contribute roots independently of the number of incoming source paths.

The mixed-heap lifetime boundary is frame-owned container retention and teardown,
then callback captures. Its current five containers have protected permanent
strong aliases with initially live registry bits. Probe 139 requires the old
array to survive without an explicit external strong alias until restoration,
then permit container destruction and weak expiry. A frame-owned target is a
proposed implementation of that ordering. A separate TargetLifetime component
now checks that lifecycle for one text array, using incremental target counts,
saved cell identities and an actual restored-element destructor read. Nested
holds and surviving-parent controls delay teardown appropriately. After the
destructor read, weak retirement and child detachment form one atomic result;
no relative observable ordering of those two updates is proved. Last-parent
removal is an explicit input to that original component. ParentRelease now
derives it from actual root overwrite and the old hash's stored strong bar
value. Hash aliases delay teardown without multiplying its one child edge;
incoming ownership is acquired before outgoing release for self-assignment.
The one registry carries parent retirement through target release. A separate
EdgeAligned invariant relates the parent bit to the actual strong bar value.
TargetTopology preserves dedicated arena occupancy and target shape/registry
liveness from valid initial states. General task views still need composition
on the mixed heap. Guarded rejection of outgoing aliases keeps this component bounded; use
the scalar alias counters when composing general child release. Scalar coherence
cannot substitute for container-to-element ownership. General allocator generation
reuse, broader shapes/keys and arbitrary source evaluation remain separate.
See MIXED-OWNERS for the checked bound. Radix-node bounds alone
do not bound function-valued task/scope map histories, list cell operations, event
history, task lookup, registry updates, encoding, arithmetic or native races.
Logical ownership also needs a separate accounting rule for shared persistent
view backing. See COUNTERS for the algorithm and explicit scope.

AliasedParent now implements probe 141's escaped read-only bar cell: hash
membership and occupied scalar storage are distinct, and captured cell IDs
remain usable after the hash dies. Container teardown drops one cell holder;
only final cell detachment releases the cell's actual strong array value.
The target parent bit denotes that occupied value, independently of hash
liveness and cell-alias multiplicity. The generic HolderDetach interface
factors the common counter/load/erase operation; whole-result scalar-kernel
equality keeps array cleanup from copying scalar destructor context.

Finite alias-aware programs preserve hash counts, cell counts/occupancy and
target ownership/liveness. Probe 142 checks direct saved-cell reads and both
cell/frame release orders, with complete event intervals. TargetCopies and
CapturedWrites now add actual copied-value registers and writable bar contents.
Acquire replacement ownership, publish the new bar and parent bit, then release
the actual old value without clearing a newly installed bit. Copies retain the
array independently of the scalar cell; frames retain their original target
through cell mutation. Reinstallation from a surviving copy restores a cell
owner before that copy is dropped. Sole-owner overwrite destroys immediately
during the write; the later cell drop adds no second event.

The finite extended proof preserves all three ownership levels and target
topology/liveness. Weak RHS copying consults current liveness, and non-target
registers may survive the tracked array's death. Only a tracked ARRAY, retained
replacement ARRAY and plain values are admitted by public writes/copies.
The current callback only reads its own selected array element. See
WRITABLE-ALIASES and BAR-CELL-ALIASES for comparisons and exclusions.

TextArena/ViewLifetime now join admitted task-relative array views to one
shared text-cell heap, cell-holder table, object counter and weak registry.
Explicit strong incoming values and local frames own the array; each active
view contributes its selected child positions once. Extra incoming copies
within that view do not duplicate its child inventory. Peer scalar-cell writes
remain shared, while local bindings and explicit structural rebindings choose
private cells. Saved frames retain identities and observe peer writes to them.

Retiring the first task's view drops only its actual children, preserving
every payload still held by another view, frame or escaped alias. Final global
release observes the last releaser's restored view before weak expiry and
detachment. A/B views with different selected values distinguish D(A) from D(B)
when release order reverses. This is a proposed async finalizer policy; 146
separately checks ordinary single-task array/element-alias lifetime. A frame
can be the last global owner and must restore before that destruction too.

Selector switching changes one selector without attaching, retiring or replaying
views. Initialization and retirement have separate costs; one release per child
position does not imply a linear whole-operation bound with list storage.
Compressed persistent view-node sharing needs an ownership refinement before
it can replace that work. Physical backing counts are not logical Perl owners.

ViewAdmission now checks dynamic fresh admission from an explicitly authorized
unlocalized donor's actual strong register. Matching live weak observers also
require that donor for a fresh view; active weak upgrades instead retain the
current view and work with a frame as sole local owner. Admission adds one
independent strong value and one holder per donor shape occurrence, without
copying payloads, importing frames or changing the recipient's escaped cells.
Fresh re-admission discards prior structural edits. Recovering those edits would
need a different non-owning association policy and explicit retention/cycle
costs. Shared parent-cell values must be counted once globally, not once per
task reading them. Joining
those dynamic edges and mixed tagged frames to this view layer, plus native
maps and incremental teardown, remains work. Admission is an atomic authorized
input, not a checked native weak-upgrade or actor permission protocol. See VIEW-LIFETIME and VIEW-ADMISSION.

SharedParentView now makes one shared parent's strong value an explicit owner
context, separate from real task contexts and scalar-holder multiplicity. This
is a reuse of the proof kernel, not a scheduler task per scalar. The actual
singleton payload supplies the referent identity; reads then use the caller's
active view. Inactive access needs explicit admission; active copies preserve
frame-only local state. A loaded identity is borrowed only for that atomic
read/copy, with no escaping or suspended uncounted reference.

The final scalar holder removes its stored strong value and source child
inventory. Real task copies can keep their private views alive; the reverse
order makes the scalar source view the final destructor's own-element context.
The executing caller is restored afterward. Indexed holder-register release allows independent peer teardown, with a
checked prefix/suffix preservation law. Current list indices can shift and
removal traverses the prefix; efficient native register lookup remains open.
One source inventory per cell here
is a bounded construction, not a general ownership rule for arbitrary shared
object graphs. The source inventory has real child costs. Writable replacement,
parent-hash teardown, object-valued children and mixed tagged frames still need
composition. See SHARED-PARENT-VIEW and probe 147.

WritableParentView now allows occupied undef/text without retaining the old
array. The actual source-context strong slot and optional plain payload are
mutually exclusive. Cell holders keep a plain cell alive after its array dies;
real task copies and frames independently retain their views. Plain overwrite
can destroy the array during the write; a sole local frame instead restores
before later destruction. Reinstallation copies a real unlocalized task-owned
value into a freshly admitted source view, adding one owner and preserving
alias multiplicity. A bounded same-target scalar identity update validates
both source and destination; no magical assignment hooks are modeled.

The finite writable proof covers existing aliases and independent release,
not new alias acquisition. Publication precedes old-owner release, but the
current destructor does not read the parent, so arbitrary reentrant observation
is not proved. Different replacement objects, weak normalization, hash teardown
and mixed frames remain work. See WRITABLE-PARENT-VIEW and probe 148.

MixedLifetime now combines hash-entry cells, array children, escaped old-cell
writes and one tagged restoration stack on one authoritative heap. A hash frame
retains a cell; only an array frame adds an independent target hold. Actual
intermediate ownership checks show that the array can survive solely through
its frame after the old hash cell is overwritten. Keep the restored private
selection through last-owner observation; only then detach its child inventory.
149 checks the two real pops. Universal preservation of this joined executor
remains separate from the earlier bounded finite-schedule results.

Source-compatible structural mutation is an architectural obligation, not just
an allocation optimization. A disposable private shape loses pushes performed
inside local. A stale owning canonical shape delays destruction of a removed
child. Maintain an authoritative structural representation with task-relative
localization records and explicit task/object association lifetime, then define
how peer structural edits interact with those records. Object-indexed association
cleanup belongs to destruction costs, never scheduler-switch materialization.
The current joined slice excludes structural edits and strong object children.
See MIXED-LIFETIME and WORKPLAN.

The joined kernel now proves full invariants for captured parent writes and
hash cleanup. This supports keeping mutable parent scalar identity separate
from array-frame target identity: changing the parent does not retarget an
existing local. A live weak parent can establish a frame owner without an
extra persistent strong value copy (probe 150). Atomic concurrent upgrade and
effectful finalizers still need their own protocols; FINALIZATION-PLAN gives
the proposed invocation-cell/ticket design and its unproved obligations.

The joined executor now preserves its full ownership invariant across arbitrary
successful finite schedules of all seven admitted commands, including each
successful prefix. Both array entry and exit derive their accounting from the
actual source shape, allocation, restoration and native counter operations.
This establishes composition for the bounded fixed-shape kernel, not general
Perl fidelity. Total unwind still requires reachable selectors; structural
mutation and finalizer callbacks must extend the same ownership ledger.

The bounded joined executor now guarantees complete selected-task unwinding
after any successful admitted program from a valid empty-stack state. Selector
provenance is a distinct invariant from ownership and is preserved by every
command. This closes a real cleanup-totality gap without adding runtime root
scans. Structural resizing must extend the provider semantics rather than
assuming this fixed-length invariant remains sufficient.

Effectful finalization now has an actual entry at the joined last-owner release.
The read-only invocation scalar is an ordinary occupied strong-reference cell;
its independent invocation and argument holders do not multiply object owners.
Return drops internal holders before deciding external rescue, and an active
ticket prevents automatic replay. Value/cell rescue later reuses the dispatcher
for another episode. This supplies a concrete foundation for structural child
release, not yet universal callback preservation or parallel finalization.

A resumable finalizer needs an actual next-instruction cursor in addition to
its root inventory and automatic ticket. The joined cursor now proves that
administrative pauses preserve that state and successful scheduler traces
consume each completed position once. The concrete rescue programs use it.
Generic callback entry also restores exact ownership from the zero-owner
boundary. Arbitrary body-step preservation and parallel peer execution remain
separate obligations; an inert identity pause would not establish these laws.

Resumable callbacks now preserve exact cell/object accounting through arbitrary
successful scheduler prefixes before return, using the same arena and active
release dispatcher. Cell identity aliases and independent copied values have
different checked counter deltas. This establishes accounting across actual
pauses; it does not yet establish full callback-domain preservation or return.
The foreign-child counterexample requires a separate supported payload domain
until recursive multi-object destruction is joined.

Callback context must retain both argument provenance and deferred view cleanup.
Public invariants now prevent argument-to-capture promotion from crossing into
the bounded array-child domain, and require each depth-zero private view to have
its actual retirement continuation. Completed supported cursors recover the
native ownership invariant while retaining read-only cell permissions. These
are proof obligations on maintained state, not scheduler-time heap scans.

The callback context proof now joins exact accounting to physical read-only
scalar support and restoration metadata through arbitrary supported pre-return
schedules. Retained invocation roots prevent premature loss of the original
argument; escaped old cells may retire normally. This is a maintained-state
contract suitable for suspended callbacks, with return and parallel execution
still separate transitions to prove.

Normal return now has a constructive completion guarantee for balanced argument
locals. It releases actual internal holders before testing rescue and retains
one explicit return-phase ticket/context through zero-owner cleanup. The same
native completion helper handles both outcomes. Full post-return invariant
preservation and finite local unwinding are the next proofs; this is not yet
an exception, cancellation or parallel-finalization guarantee.

Full callback completion now has a checked boundary back into native ownership.
The VM finish instruction consumes the active ticket only after releasing
internal argument/invocation holders, deciding rescue, and retiring canonical
and deferred private holdings as appropriate. Both outcomes preserve the full
public invariant and original read-only scalar permissions. This is a useful
implementation interface: internal cleanup may temporarily use an active-body
pin, but callers receive ordinary ownership plus no stranded retirement view.
Balanced argument locals remain required until the finite epilogue is joined.

Argument-local restoration is now an actual finite VM epilogue, proved total
from coherent admitted ownership. Normal return no longer asks the caller to
balance local argument scopes. Clearing @_ does not discard saved scalar-cell
identity: restoration can recreate slot zero, then release the holder actually
displaced by the next restoration. Complete callback schedules preserve the
public invariant and completed states recover native Valid. Unwind costs one
real restoration/release per frame within the current atomic finish tick;
constant-time task switching does not mean constant-time scope cleanup.

Retirement now has a checked noninterference contract over post-callback state:
release canonical/private holdings, expire the unrescued target, and retain
all surviving scalar payloads plus ordered events and task state, apart from
the required view removal. This prevents restoring a stale pre-destructor
snapshot from erasing guest effects. It is a suffix contract, not full callback
contextual equivalence; fresh allocation identities still need a simulation.

A blessed scalar cannot use unconditional last-holder tombstoning: its destructor
must still read and overwrite that exact scalar. The checked hash-pop entry now
transfers the last binding holder into an explicit target lease after restoring
the saved hash binding. It retains one child-reference owner without a payload
copy. Unblessed detachment remains the old kernel. Nested execution will derive
ancestor roots from stored parent continuations and return the updated shared
heap to the saved instruction; a target lease and a readonly argument cell
are distinct ownership roles.

Nested finalization now has an executable connected control: publish the parent
scalar's undef, release its child ARRAY, suspend one parent frame, run the
existing child cursor, resume at the saved instruction once, and finally release
the scalar lease. A surviving child owner takes a separate continuation outcome
that preserves the actual store. Both use one shared heap; ancestor root counts
are projected from stored frames rather than duplicated caches. The original
ownership contract is the no-ancestor specialization. Generic framed entry is
proved; general framed body/return preservation is still a separate obligation.

Child completion is now proved with suspended parents still counted, rather
than projecting prematurely to native ownership. Actual invocation release and
completion preserve the ancestor-relative boundary, including rescue; the first
completion theorem excludes private-view retirement. An ancestor lease keeps
its scalar occupied through child cleanup, and the subheap law preserves that
scalar's exact post-store value. Native reentry belongs after parent retirement.

Argument-array clearing now preserves the ancestor-relative running contract,
including repeated scalar aliases and the active ticket's deferred retirement
identity. It does not treat @_ as a set or release a payload once per alias.
The model derives the child's pre-return state through actual operations; a
separate relative ready state is needed after invocation removal, when running
argument alignment no longer applies.

The checked child handoff now crosses a relative ready state after internal
holders disappear, preserving ticket/retirement/caller identity without pretending
the callback is still running with an argument root. Actual finish and resumption
return the one saved parent frame and updated child runtime; the resumed mode
cannot repeat that child return. Native reentry is still deferred until the
parent's explicit lease is retired.

The connected nested path now recovers the complete native boundary through a
generic final scalar-lease release. Return neither unconditionally erases a
resurrected/aliased scalar nor fabricates a referent event: it removes one holder,
retains the same undef if another remains, and tombstones only at zero. Child
completion transports the admitted payload and view contracts needed by that
exit. This closes one scalar-parent/ARRAY-child lifecycle, not arbitrary graph
or parallel finalization.

The same argument-local unwind now works while an ancestor destructor is
suspended. Parent roots and pending retirement identity survive clearing @_ and
pausing with local frames still live. Finish restores those frames before child
internal ownership retires, then returns to the parent and ordinary native
accounting. Cleanup remains proportional to pending scopes within one tick;
frame retention during task switching does not perform that cleanup.

Structural mutation now has a connected single-task executor with actual child
finalization: A's current positions, saved cells and outgoing release queue are
authoritative holders over one arena. B owns its own fields, not a shadow of A.
Shifted temporaries, pushed tails, restored holes and escaped/duplicate scalar
aliases have checked executions and ownership at each selected boundary.
Object aliases do not multiply positional inventories. Queued cleanup carries
unconsumed scalar holders across a child callback. Generic removal/restoration
publication now preserves holder multiplicity, and actual successful dequeue
preserves shared-heap ownership through nonfinal release or real child dispatch
and registration. Domain/layout/phase and full callback preservation remain
pending. Ordinary clear/splice callback-visible outer
lengths in159 differ from the adapter's published-sequence policy, so arbitrary
callback access to that outer shape remains an explicit fidelity boundary.

Scalar weak identity and referent weak identity now have a joined removal control:
the removed scalar expires before B's destructor, while B survives through its
fresh readonly invocation argument and active episode. Both expire afterward
without scanning weak observers. The stored scalar observer is not an owning
root and can legitimately point at a tombstone. Production ID reuse must pair
that index with generation/liveness validation rather than reviving the observer.

The native retained-view experiment separates cheap descriptor selection from
lookup, mutation and retirement costs. Selection touches no trie nodes in its
instrumented single-worker runs. Exhaustive local restoration also exposes a
cost absent from a switch-only model: equal binding maps can retain independent
node trees per task even after all scopes unwind. Scalar identities and payload
sharing remain correct, but physical path sharing does not automatically return.
Future storage choices must measure this retained footprint; swapping back a
whole old root would incorrectly discard unrelated writes. See NATIVE-VIEWS.

The structural adapter now connects guest publication to a total cleanup
driver under one full Ready/Running invariant. The nine-command subset derives
its endpoint state from the initial language heap, including the151 shifted
temporary case. Cleanup progress uses a finite default callback, so it does
not imply that arbitrary Perl destructors terminate. This supplies a concrete
core boundary for safe publication, suspension and finalization; the SV1
experiment now accounts for both admitted task views over one current heap in
a concrete two-task execution. Shared scalar mutation reaches a suspended saved
cell without replacing either task's structure. The real final-releaser ticket
identifies task 1. Next generalize focused cleanup over an ambient peer-root
prefix and preserve the selected task through draining. Concrete checkpoint
certificates do not establish this universal pool boundary. SV1 remains a
proposed structural visibility policy; source admission, A lifetime and native
parallel synchronization need their own contracts.

Protected structural cleanup now composes with actual peer holdings, including
overlapping scalar identities, using a generalized version of the same focused
driver. Its checked footprint keeps the final releasing task selected and
preserves peer layout constraints while allowing shared reads to change.
Global ownership follows from both real context inventories and native roots,
without a release-time census. This supplies a pool cleanup boundary; multi-task
guest publication and switch composition must establish it before running the
driver. It does not introduce simultaneously active callback records.

Selected guest publication and quiescent switching now preserve that pool
boundary. Finite admitted programs compose both with total protected cleanup;
the whole SV1 interleaving derives its final invariant from one initial heap.
This closes the bounded structural composition gate without selecting default
cross-task language semantics. Before widening graph teardown, ordinary Perl's
negative-selector retention and callback-visible clear/splice structure still
need faithful mutation-staging contracts (153/159).

A bounded length accessor now demonstrates one such contract without retaining
an obsolete owning shape. Nonowning markers derive from physical source
positions, so holes and repeated cell IDs cannot move the visibility boundary.
Actual callback entry samples the chosen length and real callback execution
retains it; successful staged finish exposes current length. Its sparse
one-child comparison matches163, and its ownership/progress reuse the existing
driver. This separates observer metadata from lifetime roots, but does not
settle arbitrary callbacks reading or mutating the old array contents.

Independent reference release now composes with that completion boundary.
The actual native copy drop observes current length on real callback entry,
without borrowing the preceding mutation's length marker. Probe161 distinguishes
destruction on copy release from destruction under the later clear, across24
cases. This demonstrates why observer staging, scalar holders and independent
object owners need distinct representations while sharing one current runtime.

The opt-in negative-underflow carrier now transfers a saved scalar holder out
of its frame without changing the shared runtime or current array shape. Actual
older frames still unwind, as the165 comparison demonstrates. The carrier's
owning occurrences remain outside the optional array access context, so losing
that access does not lose retained scalar identity. This is one versioned way
to explain the observed prefix through END; it prescribes neither interpreter
internals nor post-END teardown. Retention growth remains a real memory cost.

Writes through retained scalar aliases now demonstrate why storage identity and
referent lifetime must remain separate. Installing undef in the actual saved
cell leaves its carrier holder intact, yet dispatches the removed referent's
last ownership through the same native finalizer with no outer array context.
The checked intermediate state has a live scalar containing undef and an
active, still-weakly-observable object; callback retirement clears only the
object weak identity. A second undef write does not redispatch destruction.
This closes the bounded164 write observation without fabricating array roots,
copying the old object value or choosing a global teardown policy. Threshold162
coverage and general scalar-reference source mediation remain separate work.

The negative restoration threshold matrix now checks both branches against
ordinary5.44: preserve the edited shape and retain the saved scalar below the
saved distance, or reinstall that scalar at current length minus distance.
Other filler identities survive unchanged. This reinforces the separation of
current structure, saved scalar identity and referent ownership; a single stale
array snapshot cannot stand for all three. The next async gate tests a real
finalizer waiting for a peer, since quiescent-only switching cannot establish
that progress property. See WORKPLAN for the capsule/shared-heap contract.

The callback's own suspension no longer requires freezing the worker pool in
the admitted rendezvous model. Its control capsule holds only task-owned
execution/argument roots, while the heap and target episode guard stay shared.
A peer acknowledges only after an actual allowed shared-scalar write. Owner
focus then supplies the original local/readonly argument and the peer's current
payload to the saved next instruction. Generic full-boundary preservation and
an actual last-owner-to-return schedule check this separation. It is one target
with no peer-triggered death, not yet a protocol for overlapping finalizers or
native weak upgrades. ASYNC-FINALIZERS specifies the next native evidence gate.

A transport request needs its own identity even when the same finalizer waits
twice at the same instruction. Lean and the two-worker Rust experiment now
reject an old acknowledgment after the newer reply is ready; matching only
target ticket/PC is insufficient. A deliberately weakened Rust guard fails the
focused check. The native capsule actually migrates across workers and shares
one current heap, with no lock across suspension; this remains an independent
bounded experiment, not a backend refinement or general parallel collector.
The next table must distinguish object episodes too: A can stay parked while
peer cleanup runs B. One global automatic-finalizer guard cannot serve that
case. ASYNC-FINALIZERS records the next per-target table/projection obligations.

The outgoing-value release decision now has one keyed kernel with a checked
exact singleton adapter to the existing dispatcher/drop implementation. Guard
selection follows the actual released handle, so another object's active guard
cannot suppress this target. Counter release remains a maintained key-path
operation. Allocation, task availability and callback lifetime remain outside
that decision and must be joined without losing a rejected release. This
separation supplies the first reusable part of the two-target overlap, while
preserving all current singleton behavior and failure outcomes.

The two-target entry prototype now preserves object A's row and complete task
while allocating B's argument in the same arena. It also preserves the selected
peer's current context/binding/pending request and records the supplied return
continuation. Argument aliases contribute two holders but one referent owner.
Busy-task rejection is atomic at the immediate prepared-drop boundary; the
caller must lift that result over its entire view/pop/peer operation before
claiming safety. The next checked bridge is B's return to that actual pending
peer action, with global ownership and target/capsule correspondence still due.

A peer operation now has an explicit atomic publication boundary around view
removal, pending-work advancement and possible callback entry. Its removed slot
stays a real holder in the existing release queue until dequeue, rather than a
hidden copied value. Generic root multiplicity is unchanged at preparation.
Failure after preparation preserves the original operation input, and a new
child returns to the matched request. The next continuation seam is exact child
return to peer work before A's original request can be answered.

A child finalizer's return is now a real continuation boundary. The actual
stored child capsule supplies its return site, and matching pending peer work
advances once from awaitingChild to afterPop. The original finalizer stays
parked; a reply still has to occur. Public child callback operations consume
the slot, preventing another completion. The protocol does not substitute for
shared-arena ownership/domain proofs: stored rescue counts and canonical payload
admission still need their full global invariant before overlap is claimed.

## Overlapping episodes and control handoff

Two target rows and task-owned heap-free capsules suffice for the checked
execution in which A's destructor waits while B's destructor runs and returns.
One actual arena, counter tables and frontier remain authoritative. Retained
local bindings and readonly argument holders stay rooted without copying the
heap at suspension, and later resume sees the peer's ordinary shared write.
All 23 actual checkpoints have complete ownership and protocol certificates.

Scheduler ownership needs its own invariant beyond message identity: a valid
answer does not authorize stealing selection from a newly active peer callback.
An authentic saved-frame/pop regression exposed that path; the guarded handoff
now waits for the selected peer to be idle. This design result supports the
feasibility argument, while generic preservation, singleton representation
correspondence, arbitrary callbacks/graphs and native parallel refinement remain
open. See ASYNC-FINALIZERS for exact scope and the regression.

The first singleton projection equations compare real counter and arena
operations, registration and argument observation with the reference runtime,
including failures. Flattening retained outer contexts into proof-only scalar
holdings avoids inventing private views or child-object frame owners. Entry
observation review found and corrected a live-weak-head discrepancy in the new
fixed callback tape. Whole entry/drop and clear/finish correspondence remain
open; this is an initial representation bridge, not a full refinement claim.

The representation bridge now compares whole first-target entry, dispatch and
scalar drop as complete Option Runtime results, including failures. Thus the
new per-target guard and task-owned capsule preserve the old release behavior
for this fragment, rather than merely reproducing a selected successful trace.
Argument clearing and terminal return correspondence remain separate steps.

The default argument-clear opcode now preserves the representation relation
while releasing one of the two real scalar holders. Composition must carry the
entry-established argument/invocation identity; equal holder counts alone do
not identify the remaining owner. Both finish outcomes still need the explicit
terminal cursor/cleared capsule relation.

Both finish outcomes now preserve the singleton relation, including actual
canonical-cleanup failure and the return-list/capsule/observer contract. The
old completed cursor and new consumed task slot have different representations;
a proof-only terminal shell relates them without retaining a heap snapshot.
The remaining composition must derive each step's argument identity and holder
count from admitted entry. Other strong scalar owners are covered at finish;
escaped holders of the invocation scalar itself need a separate extension.

The singleton construction now runs from a public initial heap through peer
nonfinal pop, owner localization/last pop, callback completion and restoration.
The old comparison includes the real release-debt input and dispatcher, not
only a projected registration state. A generic public-pop equation and exact
root delta quantify the selected task, location, arena and unrelated holdings.
The complete integration uses three finite text configurations on one topology;
argument identity/counts and terminal ownership follow actual execution and the
old generic callback theorem. Arbitrary initial layouts still need their own
coherent-entry composition proof.

Actual public last-owner entry now derives fresh counts for arbitrary arena size,
selected task and cell identity from the original global ownership predicate.
No preallocated shadow, fresh-count assumption or post-entry endpoint certificate
is needed: lookup failure/coherence gives zero at the frontier, then actual
allocation gives two holders of one strong payload. The generic footprint also
frames unrelated rows and tasks. Uniqueness of ticket history and total canonical
retirement remain separate from this storage theorem.

The generic original-source proof now reaches clear with one real invocation
holder and one actual strong payload owner. Ticket, readonly argument identity,
observer and complete scalar coherence follow real entry/body effects. This
removes per-instruction holder assumptions for the uninterrupted default tape.
Canonical retirement still needs the source inventory for all duplicate child
positions and independent peer holders.

Plain canonical retirement now has generic actual-helper totality with duplicate
positions and independent retained holders. Reusing the exact scalar helper
projection avoids imposing the reference VM's whole target-domain restrictions
on unrelated objects. The original root inventory supplies multiplicity, and
source child IDs are proved disjoint from the two released scalars. Retained
stored payloads survive; weak observations must still consult the retired target
registry and may become undef.

Generic original-source execution now finishes and returns without fixed arena
or child IDs. Its all-cell equation accounts for exactly the popped occurrence
and retired canonical multiplicity; the temporary argument's ownership cancels.
Retained peer/other-target cells keep their stored payloads, while weak handles
to the retired target now observe undef. The remaining storage closure matches
that equation to actual final roots and both target rows; history/scheduler
closure needs its own valid-control hypotheses.

Whole final ownership is now recovered for both targets after the actual public
source execution. Actual roots and cached counts are proved separately and then
matched, so unrelated rows and retained scalar aliases remain covered. The next
boundary carries valid control/history and parked callback capabilities through
the same phases; memory accounting alone cannot authorize a scheduler handoff.

The default guest path now preserves scheduler selection, unique bounded ticket
history and complete episode publication at every body boundary and return.
Foreign capsules retain their actual readonly strong invocation payload and
request/control association against the current shared heap. This separates
storage framing from control authorization. Intermediate whole ownership and
the remaining domain/guard/peer fields still need full Valid composition.

Whole ownership now also holds at each body prefix, derived from the original
public source. Suspension checks need only the executed prefix; future drain
success is required only for the returned-phase result. Registration and
observation retain roots, and argument clearing releases one of two invocation
holders without changing its payload owner. Domain/guard/peer closure remains.

Peer-continuation closure now distinguishes a waiting request from an answered
one. Two-task guest availability excludes the former through actual matching
peer-work requirements; an answered foreign capsule stays parked and intact.
This is a bounded scheduler fact, not a ban on independent rendezvous in a
larger pool. Domain and guard fields remain before full Valid composition.

Both directions of guard/capsule association now survive every actual guest
phase, including observer bounds, mutable argument-list shape and pending
answered-request control. Domain preservation is the remaining Valid field;
its parent/child separation must cover both canonical rows and shared IDs.

The generic uninterrupted default guest execution now preserves the entire
new two-target Valid contract at every actual callback boundary. Original
source validity derives successful execution and all intermediate/final
certificates; helper success or endpoint validity is not an admission premise.
Shared canonical children retain actual owning support, while expired argument
observers need only remain allocated IDs. The next composition boundary is
target/return-site generalization and real async-step preservation, not another
finite topology or an assumption that uninterrupted helpers cover interleavings.

Logical target symmetry now covers actual owner-counter mutation/release and
whole referent dispatch, plus complete storage ownership. Physical handles and
scalar payloads stay fixed; only logical row/key/control tags change. Canonical
enumeration may reverse while holder multiplicities remain equal. Allocation,
entry and whole Valid symmetry are still needed for full execution transfer.

Actual acquisition, allocation, episode entry, dispatch and scalar drop now
commute with logical target renaming, including failed Options. Full-state
involution covers pending peer work and ordered returns. Public guest pop,
callback execution/return and complete Valid symmetry remain before transferring
the existing guest theorem to the other target.

Actual public pop, registration, argument/canonical cleanup and both callback
return sites now have complete Option symmetry. Exact saved peer capabilities
and awaitingChild stage remain required. Whole finish/tick and remaining Valid
symmetry still precede complete execution transfer to the other target.

Whole actual finish and tick now commute, including failure, surviving owners,
retirement and both return sites. The remaining execution-transfer gate is
complete Valid symmetry, whose active-row inventory may change enumeration
order while chronological dispatch and return lists retain their order.

Complete Valid now survives logical target renaming. A permutation accounts for
active-row enumeration, preserving unique episode publication without imposing
completion order. Next state the actual complete guest trace for either target
directly in the original heap, transferring the existing first-target proof.

The complete public default guest trace now follows for either target directly
in the original heap. Its observed phase exposes the actual running PC-1
capsule, ticket, invocation and current association needed to request a peer.
Peer availability is independent. The next gate is current-state async-step
preservation: legitimate peer work may change storage and advance the frontier
before the original callback resumes.

Guarded acknowledgment resume now preserves complete Valid directly from the
current state. Its idle-peer preflight and current matched owner capability
authorize selection; a storage frame alone would not. Request publication and
reply's intentional plain scalar write still need their own complete control
and payload-preservation arguments before interrupted-path composition.

Actual peer request now preserves complete current-state Valid and has
conditional totality from the observed owner capability plus a distinct idle
peer. Waiting-owner and selected-peer records publish together, with one fresh
request ID and unchanged heap/ticket frontier. Reply's intentional aliased plain
write is the next separate storage/control boundary.

Actual reply now preserves full Valid through an intentional current-view plain
scalar write followed by acknowledgment. Every view alias to the resolved ID
sees the new text; unrelated payloads, holder/strong-owner counts and chronology
stay. Mismatched requests publish neither effect. Current callback proofs must
now handle at-least-two holders at clear and escaped scalar aliases at finish,
covering both real detachment and continued target liveness.

Current registration/observation now preserve full Valid and are total for
either return site. Actual PC0 establishes observer/invocation identity, which
Valid's allocation bound alone does not. PC1 clear now derives at-least-two
support and actual extra+2 to extra+1 execution from current roots; full clear
root/counter closure and both PC2 alias branches remain next.

Full current clear Valid and totality now follow from actual root/counter
multiplicity with extra aliases retained. Finish must next distinguish live
invocation scalar, expired invocation with another target owner, and full target
retirement. Observer conclusions require explicit identity carried from PC0.

Current finish now has derived readiness and three exhaustive ownership cases.
A shared internal return seam preserves the actual parked owner/guard/request
and protects its strong argument via rooted ownership, not matching alone.
Consumed guard removal leaves one ticket debt until actual return publication;
that gap cannot suspend. Return uses current storage and preserves every owning
root. Actual storage branches and full finish validity remain to be connected.

The shared finish return seam now derives complete current-state Valid,
including both guard directions, canonical payload admission, exact parked
request matching and peer stage advancement. It uses current rooted ownership
and a storage footprint; final validity is a conclusion. Actual finish paths
must next derive those premises without a runtime root census.

Actual finish with a surviving invocation alias now derives successful public
execution and complete Valid. One holder disappears while the scalar's single
strong payload owner remains. Thus guard removal keeps the target and canonical
children live without altering any referent-owner counter. The complementary
final-scalar-holder cases remain next.

Final invocation detachment now derives actual tombstoning and exactly one
full-handle target-owner decrement, with active-guard redispatch suppression.
A different occupied strong scalar can keep the target live after invocation
expires. This second public finish path has total execution and complete Valid;
scalar observation and target weak liveness are therefore distinct outcomes.

All three current finish cases now derive public execution and full Valid.
Canonical teardown consumes real occurrence multiplicity; shared children stay
occupied. Any valid stored running callback has a successful next tick, while
parked callbacks cannot run. Existing interrupted start/tick/request/reply/resume
schedules preserve full Valid at every successful prefix without restoring old
storage. Peer-pop entry remains its own authority/storage composition gate.

The real needsPop source now derives authority and an exact public dequeue /
scalar-release decomposition. Moving the position into the queue keeps every
holder occurrence; dequeuing creates one release debt. A final outgoing scalar
cannot also be any remaining continuation root. Fresh child entry and no-child
publication still need their separate current-state closure proofs.

Real same-waiting-target pop cannot dispatch a new child: parked invocation
roots retain scalar holders or an independent strong payload owner. The generic
no-child publication closure now protects full current capsule contracts through
actual rooted erasure. Concrete nonfinal scalar and hole public pops derive
complete Valid, sharing one optional-holder debt law. Final weak scalar release
must leave object owners unchanged; final strong payload release decrements one.

Final peer scalar release now distinguishes payload ownership explicitly. A raw
weak/plain payload disappears without any object-owner change. A strong payload
decrements only its full-handle target; a remaining owner keeps that target live.
Both real public paths preserve full Valid, as does every same-waiting-target
pop. The remaining nonempty-cell entry path creates a new distinct-target child.

Real distinct-target child entry now derives the actual public pop, saved peer
return and complete current Ownership. The outgoing payload is replaced by one
new strong invocation payload with two scalar holders, preserving referent-owner
totals. Fresh control uses the current frontier and retains the exact parked
owner. Full entry guard/domain/ticket closure remains separate from Ownership.

The actual async callback/rendezvous kernel now composes across peer-pop child
entry and return with all seven invariants. Original history proves fresh ticket
uniqueness; parked arguments stay strong and readonly through real tombstone /
append. Every successful public peer pop preserves Valid, so the existing finite
schedule fold includes it without caller case classification. Native overlap
must next test the current shared-heap protocol on real worker threads.

The native two-target experiment now demonstrates real worker migration with
one current VM heap and overlapping finalizer lifetimes. The resumed worker
resolves its own private local and current shared scalar through the selected
view. A's old ticket survives B's newer episode/frontier. Matching-busy and
obsolete-answer mutants discriminate separate guards. Five tests include selected
guest-pop preflight and actual COW mutation. The mutex supplies serialized
publication, not a fine-grained parallel-memory refinement or throughput result.
