# Planning: effectful automatic finalization

This protocol now has a joined execution layer and the concrete checked
observations described below. It does not yet have universal callback-step
preservation or source-level exception/cancellation semantics. Astra independently checked the language
controls below on ordinary Perl 5.44.0 during planning. The joined executor below now records the argument-cell observations.
Keep its generic laws and concrete certificates distinct from unproved
arbitrary callback composition.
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
The joined layer now has an elaborated Lean observation comparison.
It is not a source-parser or Perl-exception refinement.

## Joined runtime and checked boundaries

MixedLifetimeFinalization starts from the actual final ARRAY pop in 150. The
same radix release operation consumes the frame owner. Its last-owner branch
creates a ticket before weak retirement or child detachment. Fresh allocation
puts the strong argument value in the existing scalar arena. Invocation,
argument-array entries and saved argument-local cells have explicit additional
continuation roots. Ticket metadata and weak observers own no values.

Clearing @_ detaches argument holders while the invocation root retains the
same scalar. Value rescue creates a task value register and one object owner;
cell rescue creates a captured-cell holder and no duplicate payload. Read-only
checks use the actual target scalar on argument and escaped-capture writes.
Local argument rebinding selects a fresh cell and transfers the saved holder;
clearing @_ inside that local still restores the saved cell into missing slot
zero. Referent text mutation updates the actual restored array child.

Return removes argument and invocation holders while the ticket remains
active, suppressing duplicate automatic dispatch. It then distinguishes rescue
from death, retires weak identity/children when necessary and finishes the
saved private-view cleanup. Releasing either rescue uses that same dispatcher
and creates a second automatic episode. The invocation-cell weak observer and
stored object weak observer exhibit the distinct outcomes recorded in 152.

Generic laws prove actual last-owner entry, preservation of the releasing view
and weak identity at entry, one fresh read-only argument, ticket freshness
under FreshHistory, no automatic redispatch while active, write rejection by
scalar identity, and holder-preserving restoration into a missing argument
slot. Eighteen actual callback boundaries satisfy exact all-Nat cell holder
counts, occupancy, object owners, liveness and canonical presence. The no-rescue
execution preserves the atomic 150 guest observations and old cells, with one
extra invocation tombstone. This is a concrete refinement certificate.

The 152 comparison elaborates the same observation controls onto the actual
150 trigger and restored array; it is not identical source execution. Read-only
failure is Option rejection, not a proved Perl exception. Identity-only suspend proves only an inert pause. The explicit cursor
below now establishes next-instruction resume. Universal supported-prefix
ownership and preservation of ticket/continuation alignment, generic
no-rescue refinement, explicit nested DESTROY calls, exceptions and cancellation
remain open. List arenas, read-only inventories and history lists have explicit
traversal costs and monotone allocation; they are not native storage bounds.

## Explicit callback cursor

MixedLifetimeCallbackCursor carries actual instruction code, the next position,
automatic ticket identity and releasing task. A paused or completed cursor
cannot execute. Pause/resume retain code, position and the entire rooted
runtime. Every successful tick advances exactly once; every successful finite
scheduler trace advances by its count of actual ticks and keeps the same code,
ticket and task. This rules out replay of a completed source position within
the admitted scheduler protocol. It does not prove parallel peer execution.

The three observation programs now execute through that cursor. Pausing after
value rescue resumes at clearing, leaving one copy; pausing after local argument
clearing resumes at saved-slot restoration. Completed callbacks cannot reenter
through another tick. WellFormed combines Ownership, ticket/invocation/view
alignment, fresh history, code bounds and active/completed phase. Actual starts,
selected suspended prefixes and ends have checked certificates; pause/resume
preserve WellFormed generically. Universal body-step preservation is still open.

MixedLifetimeFinalizationOwnership separately proves generic callback-entry
ownership from the actual zero-owner release boundary: two scalar holders,
one occupied strong payload, exact all-key counters and current weak identity.
Its premise describes the transient debt-free last-release boundary; arbitrary
raw calls to beginEpisode are not a source execution theorem.

Cursor initialization also consumes an explicit awaiting-start marker published
by the real episode entry. Executing cursors keep that marker consumed, and
successful scheduler traces cannot initialize another cursor from their current
runtime. Repeated start after value rescue or localized argument clearing is
rejected. The scheduler retains the current cursor rather than reconstructing
it from a ticket. As with all state-transition theorems here, this assumes one
authoritative current state; historical immutable states are proof values,
not independently executable worker handles.

PublishedHistory separately requires distinct dispatched IDs and membership of
the active ticket at the frontier. FreshHistory alone only bounds prior IDs;
it is not by itself a uniqueness or active-ticket publication theorem.
Actual histories and public cursor boundaries check both predicates.

## Universal accounting before callback return

MixedLifetimeCallbackPreservation now proves all nine supported nonreturn
instructions preserve the five-field Ownership boundary for arbitrary admitted
successful states. Argument observation adds no owner. A value rescue adds its
actual copied referent occurrence; cell rescue adds one holder. Local argument
entry allocates a plain cell and moves the old argument holder into saved state.
Exit restores that identity, including missing slot zero, then drops the actual
displaced holder. Clearing arguments and dropping rescues release their actual
payload through the active-ticket dispatcher. Plain referent text assignment
preserves occupied-cell and object counts, including overwriting a weak value.

The active dispatcher changes only the object counter and consumes the actual
payload debt. A removed cell holder is a distinct debt from a detached scalar's
strong reference value; neither becomes an extra independent copy. The shared
arena proof tracks exact counts at every Nat key. No root reconstruction enters
the operational path.

The instruction laws compose through actual cursor ticks and arbitrary
successful scheduler prefixes ending before return. Actual value-rescue and
local-clear prefixes instantiate that universal result. This extends the
concrete ownership certificates but does not yet prove full WellFormed
preservation, normal return totality or arbitrary callback source elaboration.

A checked foreign-child counterexample satisfies target-only Ownership and
still cannot return: this bounded finalizer cannot detach a strong foreign
child as if it were plain text. The next phase must carry admitted payload,
plain canonical/private/saved-child domain and role separation alongside
ticket/continuation alignment. General recursive object graphs require a
wider dispatcher, rather than weakening that domain premise.

## Supported payloads, argument provenance and native reentry

MixedLifetimeCallbackDomain separates target accounting from the supported
payload/capability domain. Scalar strong references name the tracked target;
canonical/private/saved-array children have nonstrong payloads. Parent authority
includes ordinary native parent cells plus invocation, current argument and
saved argument-local roots, since an argument can become a captured scalar.
Those roles are disjoint from array children. Read-only IDs stay inside the
monotone arena, so a fresh local scalar cannot inherit an obsolete future mark.

Generic laws preserve this domain under actual erasure with retained roots,
fresh admitted publication and plain text assignment. Actual episode entry and
local argument entry instantiate them. All eighteen observation boundaries
satisfy the domain, and the foreign-child control is explicitly rejected. These
laws introduce no operational inventory scan; source operations maintain the
same counters and identities as before.

Public WellFormed now additionally carries native frame targets, exact array
depth and a bidirectional view/retirement relation. A task has a view when its
array depth is positive, or when its specific depth-zero view is retained by
the actual pending private retirement. The ticket and runtime retirement records
must agree. Second rescue episodes can have no private view and no retirement.
Removing both records from the first episode is explicitly rejected: raw return
would otherwise retire the object while abandoning a depth-zero private view.

A completed public WellFormed cursor projects to all eleven MixedLifetime.Valid
ownership fields. The three completed observation programs instantiate that
bridge. This is an ownership projection: Runtime's persistent read-only
attributes must still guard later guest writes through escaped scalar aliases.
It is not permission to erase those attributes or bypass the runtime wrappers.

Universal preservation of the stronger payload/role/native alignment through
all body instructions, normal return totality and generic no-rescue observation
refinement remain next. A correct target count alone discharges none of them.

## Full supported body-prefix preservation

MixedLifetimeCallbackContext now transports the full public boundary through
every supported successful nonreturn instruction and arbitrary successful
scheduler prefixes ending before finish. Its context projection preserves
actual pending frames, view cell IDs, cached depth, releasing task, weak registry,
canonical inventory and ticket/continuation history. Text mutation can change
the referent's contents without changing that restoration context.

Read-only support is per physical scalar: its payload is unchanged or absent.
The relation composes and permits last-holder retirement of an escaped cell.
For the current invocation, poststep Ownership and the retained invocation root
rule out absence, preserving its actual strong value. Erasure, fresh locals,
guarded referent writes, value and cell rescue, capture release, argument clearing
and missing-slot restoration instantiate these laws. Exact extended parent roles
continue to exclude array children when arguments become writable captures.

Actual paused value-rescue and local-clear prefixes now instantiate the full
generic theorem rather than relying only on closed field certificates. Finish
is deliberately excluded. Normal return will first require balanced argument
locals, then clear arguments/drop invocation and distinguish rescue from death.
A real finite local unwind can subsequently discharge that precondition.

The cursor currently admits straight-line instruction lists. Its monotone
position theorem does not prohibit intentional repeated instructions in future
guest loops; richer control flow needs a continuation-preservation formulation.
Peer execution against a changing shared heap and native parallel arbitration
remain separate from this pause/resume scheduler.

## Total normal return with balanced argument locals

MixedLifetimeCallbackReturn now proves that the actual returnFromCallback
operation succeeds when its supported input has argumentFrames = []. It first
derives total cell release from a positive coherent holder count, exact object
accounting and admitted payloads. Actual argument removal supplies the holder
debt. Clearing every remaining argument is total and changes only memory and
argument entries; the invocation root remains independently retained.

Dropping that invocation root then produces ReturnReady: the automatic ticket
still retains the body, all internal holders are gone, and guest owners can be
zero. The record retains the actual releasing task and matching retirement
continuation. Only at this boundary does completeEpisode distinguish rescue
from death. That helper is called by the real return operation, not a separate
comparison executor.

At zero owners, canonical retirement is total and restores ordinary ownership,
payload domain and native view metadata while clearing weak identity. At
remaining owners, weak identity stays live. Matching private-view retirement
then succeeds in both cases, charging its actual positional holdings. All
three 152 return controls instantiate this totality result. The final array
pop after the inner hash restoration in 149 also follows this finalizer path
and agrees with its atomic observations modulo the fresh invocation tombstone.

This theorem establishes existence of a successful normal return. The next
proof must preserve the full public boundary for that returned state and join
it to finish. An actual finite argument-local unwind can later remove the
balance precondition. Exceptions, cancellation and preemptible cleanup phases
are not inferred from this normal-return theorem.

## Full normal completion and the actual finish instruction

MixedLifetimeCallbackCompletion now proves full post-return preservation, not
just existence. Both branches of actual completeEpisode produce Completed:
ordinary ownership boundary, admitted payload/child roles, exact native view
alignment, empty internal argument/invocation/frame roots, no active ticket and
no deferred retirement. Private retirement removes its depth-zero view exception
and releases actual positional holders. Metadata transport preserves dispatcher
history and read-only permissions; resurrection does not make its escaped
argument scalar writable.

The actual cursor finish tick now preserves full WellFormed. A running,
unpaused cursor selecting finish with balanced argument locals also has a
successful tick and a well-formed completed result. The no-rescue, value-rescue
and cell-rescue programs instantiate generic body-prefix and finish preservation,
rather than relying on closed end-state certificates for this result.

Argument-local balance is still an explicit precondition. Next implement and
prove the actual finite leaveArgument epilogue, including restoring a saved
slot after argument clearing. Exceptions/cancellation, general referent graphs,
peer execution and native parallel arbitration remain separate obligations.

## Automatic finite argument-local unwind

The real finish instruction now calls returnWithArgumentUnwind. Its epilogue
executes leaveArgument once per pending argument-local frame before ordinary
argument/invocation retirement. MixedLifetimeCallbackUnwind proves every pop
is total on the admitted active boundary, removes one actual frame, and preserves
Ownership, Domain, callback Context and read-only support. Induction on the
actual frame count establishes finite total unwind. Transported ticket/native
alignment then feeds the checked normal return.

Full finish totality no longer requires balanced argument locals. Actual finish
preservation and arbitrary successful callback scheduler traces preserve full
WellFormed, including traces that finish. A nested two-local program clears
arguments and returns without explicit leave instructions: the epilogue restores
saved cells 7 then 6, releases both temporary cells, and reaches native Valid.
Its no-rescue events and registry match the existing control, modulo extra
allocation tombstones. Probe 154 independently observes the original argument,
saved outer local and object staying weakly visible inside the callback after
clearing arguments, then all expiring on return. It is oracle-only; the model
currently stores only the original argument weak observer.

The epilogue executes within one scheduler tick. Its work grows with pending
cleanup depth; this is not a constant-time unwind or a proof of suspension
between pops. Scheduler switching itself must retain a cursor/root handle
rather than unwinding scopes. Exceptions, cancellation and interrupted cleanup
still require explicit continuation policies. Astra accepted this checkpoint.

## Refinement scope before graph composition

No-rescue is not the same as a passive callback: dropCapture can remove a
pre-existing native capture without rescuing the target, and referent writes
are intentional guest effects. For general callbacks, retirement must refine
the suffix on the actual post-callback guest state. First compare a fixed
passive body (weak observation, argument-only locals/clearing, return and
scheduler pauses) with atomic cleanup. The observation relation must include
old scalar lookups/holders, task bindings/views/stacks/captures/copies, canonical
storage, registry/weak observations, selected task, target count and ordered
events. Extra append-only dead invocation/local cells may remain with zero
holders; old read-only membership is unchanged. A terminal comparison is not
contextual equivalence under future allocation without an ID-renaming simulation.

Probes 155-156 provide the next connected graph gate: a blessed scalar released
by actual hash-local restoration still owns its ARRAY-valued contents while its
own destructor runs. Clearing that contents invokes the child destructor inside
the parent callback, with the parent weak reference still live. See
STRUCTURAL-PLAN for the required scalar-holder and per-target ticket bridge.

## Checked post-callback retirement suffix

MixedLifetimeCallbackRetirement now proves a generic law for actual
completeEpisode when ReturnReady has zero target owners. It consumes the
actual post-callback memory, not an earlier guest snapshot. The returned state
has Completed; its tasks match the input except the matching deferred view
removal; its target counter table is unchanged; its registry is exactly the
input registry with that target retired; canonical storage is absent; and
ordered events are unchanged. Scalar storage is a same-length subheap:
every surviving payload is exactly its post-callback value. The selected caller
is retained. Consequently the target weak identity expires and native ownership
is zero. The actual 152 no-rescue internal-holder release instantiates this law.

Private retirement has its own generic actual inventory-release law. Together
these establish noninterference of the retirement suffix with guest writes,
captures and copies. They do not yet prove whole passive-callback equivalence
to the earlier atomic executor or ID-renaming simulation for future allocation.

The suffix also proves exact holder deltas for every scalar: final count plus
its occurrence multiplicity in canonical and private retired inventories equals
the initial count. Occupancy therefore characterizes survival exactly: retired
multiplicity must be smaller than the initial holder count. This covers duplicate
positions without treating their list as a set; the subheap law then identifies
the exact retained payload. Astra accepted the suffix and recommended the
connected blessed-scalar release gate before full passive-body simulation.

ScalarFinalizationEntry now proves the actual restored hash binding precedes
last-holder blessed scalar entry, retaining actual contents and one child owner.
Unblessed/nonfinal paths use the original scalar detachment kernel. The explicit
target lease is not the readonly Perl argument cell. Next compose one saved
parent frame with the existing child executor using projected ancestor roots,
then execute the nested child callback and resume the parent once on the same
heap. Native ownership reentry requires empty ancestors. Probe 156 remains
oracle-only beyond its checked entry boundary.

FramedOwnership now parameterizes the existing child ownership contract by
projected suspended-parent roots; the original API is the empty specialization.
Generic actual callback entry and parent-store child dispatch support this
boundary. Parent store publishes undef first and preserves existing sidecars.
Its no-dispatch outcome retains the completed store and advances the parent.
The actual prepared156 program now starts the child, runs it with pause/resume,
resumes parent once and returns, recovering native Valid. Its observations match
Perl156, but framed child body/return invariants currently have concrete end
certificates, not universal preservation. Parent scalar argument construction
and scalar weak generation handling remain open.

## Generic child completion under suspended-parent roots

FramedFinalizationReturn now proves actual invocation-holder removal total
under ancestor-relative ownership and the supported payload domain. The existing
active-cell-release core is generalized by ancestor inventory; its old API is
the empty specialization. No suspended parent root is counted as another child
value owner.

After internal holders have retired, actual completeEpisode is total and
preserves framed ownership when its ticket has no private-view retirement.
At zero owners it retires the actual canonical inventory against native plus
ancestor holdings, expires the child registry and preserves post-body task
state/events. If the child was rescued, it keeps the current memory live and
retires only the automatic ticket. Both outcomes are subheaps. Framed occupancy
and ancestor multiplicity prove that every retained parent payload remains
exactly its current value; an occupied undef scalar is not an erased scalar.

The actual156 invocation drop and child completion now instantiate the generic
results. Its cleared pre-invocation body input still has a closed ownership
certificate. This does not prove arbitrary framed argument/local/body/domain
preservation, completion with a private view, or final scalar release generically.
Those remaining interfaces must be joined before claiming universal nested
callback schedules or unrestricted object-graph finalization.

Astra accepted this accounting suffix and highlighted the next phase obligation:
the composed handoff must carry the active ticket's continuation equality with
runtime.waiting through internal-holder removal. The suffix theorem itself
currently checks the ticket has no continuation; it is not a replacement for
that phase invariant. Next derive the cleared argument state generically (with
repeated holder IDs), transport domain/context, then join start/body/return to
the saved parent instruction.

## Generic argument clearing retains the running phase

FramedFinalizationBody now proves the actual argument-clear loop total under
suspended-parent ownership and the admitted domain. Every argument occurrence
contributes one holder, including repeated IDs. The generalized core proofs
preserve FramedOwnership, Domain, Context and read-only support. They retain
Aligned, including ticket.continuation = runtime.waiting, and NativeAlignment;
completed clearing leaves arguments empty. The existing no-parent interfaces
are corollaries of these generalized proofs.

Probe156's cleared ownership/domain now derive from actual start, weak argument
observation and generic clearing. Invocation-removal domain derives from the
actual staged root change and framed cell-release transport. The former closed
pre-invocation ownership/domain certificates have been removed from this proof
path. The initial supported Domain is still a fixture fact. Astra accepted the
checkpoint. Next join balanced no-private return to the saved parent instruction
using a relative ready record after invocation removal, then prove final cleared
parent-lease release recovers native validity whether or not other aliases keep
that undef scalar alive. General framed locals/private retirement remain open.

## Relative ready state through actual finish and resumption

The core FramedReturnReady now generalizes ReturnReady; the old public interface
is its empty-ancestor specialization. Actual balanced clearing and invocation
removal produce this relative ready record with ownership, domain, native
alignment, the real active ticket, empty internal holders, releasing task and
matching pending-retirement identity. Running Aligned is not incorrectly
required after its invocation root has gone. The earlier ancestor invocation
lemma is now a corollary of the same generalized core rather than a duplicate.

FramedFinalizationHandoff composes this record with no-private completion for
rescue and death, establishing total balanced return and sidecar preservation.
The actual successful finish tick preserves framed ownership and clears the
child ticket. A general resume theorem consumes that completed child control
and returns exactly the saved parent frame with the child's actual post-return
runtime. Repeating resume on the returned parent state fails. Probe156 now
derives its final child finish and PC1 resumption through these generic laws.
The initial supported Domain and native/ticket alignment remain fixture facts.

The lower return theorem proves totality; the cursor handoff theorem separately
assumes a successful finishing tick. Balanced locals and no private retirement
remain preconditions. Astra accepted this checkpoint. Next export domain/native
alignment through completion and prove generic singleton cleared-parent lease
release to native Valid, both with another surviving alias and without one.

## Generic scalar exit recovers the complete native boundary

ScalarFinalizationExit now proves the real cleared scalar lease release total
for a singleton suspended parent with empty child internals. It consumes exactly
one actual holder, preserves the selected caller, events and runtime sidecars,
and recovers Domain, NativeAlignment, ordinary Ownership and all native Valid
fields. A remaining ordinary alias retains exactly the same undef scalar;
releasing the last holder tombstones it. Occupancy, the exact counter delta and
Subheap establish both outcomes without assuming that parent return must erase
the scalar. The existing public completed-cursor projection now specializes a
shared quiescent-runtime native-boundary theorem.

The no-private child completion has generic storage/control and relative-ready
Domain/NativeAlignment transport. Probe156 uses those results followed by the
generic scalar exit; its final closed native-validity certificate is removed.
Initial supported domain and phase facts remain fixture facts. The source-
elaborated comparison still omits parent argument-cell/scalar-reference creation
and scalar generation registry as documented above. Astra accepted the complete
bounded path. Next frame the existing argument-local unwind kernel, then join
structural edits that displace different cells and measure persistent-view
switching. Multi-target finalization and native parallel protocols remain open.

## Ancestor-framed automatic argument-local unwind

The existing local-entry/exit and finite unwind kernels are now parameterized
by ancestor roots. Their empty-context APIs remain corollaries. A saved argument
holder transfers back into a missing slot after @_ clearing, and every actual
pop decreases the frame count while preserving ownership, domain, readonly
support and callback context. No separate child cleanup interpreter is added.

The actual no-private child returnWithArgumentUnwind is total with arbitrary
pending argument locals. Actual finish and saved-parent resumption no longer
require balanced locals. Generic domain/native transport follows the real
unwind and relative ready completion, supporting the final scalar-exit theorem.
Probe157 independently combines an outer hash-local blessed scalar, nested ARRAY
child destruction, local $_[0], argument clearing and return. The VM example
pauses with the saved original still pending, restores it through the actual
epilogue, completes both returns and derives native Valid through generic laws.
The elaborated comparison reads actual weak argument/scalar/object observations,
argument length and restored binding. Astra accepted the checkpoint.

Private-view retirement under ancestor roots, arbitrary nested guest methods,
parent argument-cell/reference construction, scalar weak generations and native
parallel execution remain separate. Next connect structural array edits to
actual child dispatch and measure view-switch/storage costs.
