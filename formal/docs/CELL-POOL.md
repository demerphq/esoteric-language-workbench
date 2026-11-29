# Shared scalar ownership across retained tasks

The scalar-cell model now composes over a fixed finite set of tasks. Cells and
the weak-generation registry are shared current state. Each task retains its
own binding, saved cell IDs, capture registers and independent reference-value
owners. Scope exit in one task must respect holders and value copies retained
by every peer, including a suspended peer.

This remains a bounded nongraph ownership construction. It does not yet join
the aggregate-view providers and reentrant callback control into one lifetime
model, and it does not implement native parallel reference counting.

## Read-only peer holdings

`CellOwners.State` now accepts ambient cell holders and ambient value owners,
with empty defaults for the earlier single-context construction. These affect
last-cell/last-object decisions and the holder invariant. They are not inserted
into the executing task's capture or external-value registers. The kernel
proves that actual operations preserve these read-only inputs. Empty local
registers still reject a drop even when peers retain corresponding owners.

`CellPool` builds a snapshot from the current shared cells and registry plus the
selected task's private payload. Ambient summaries enumerate the other tasks,
excluding the executing task. The finite `Fin n` index set prevents phantom
tasks and duplicated task IDs in that enumeration. A committed result updates
shared state and the executing task's private fields; it discards the ambient
summaries. Peers keep their private control payloads.

The snapshot has exactly the global holder set. Its strong count equals the
shared occupied-cell contributions counted once, plus every task's independent
value occurrences counted with multiplicity. Merely sharing a scalar alias does
not create another object-reference value owner. A peer's copied value does.

## Checked invariants

Global coherence has both directions: every retained holder resolves to an
occupied cell, and every occupied cell has a task holder. The kernel snapshot
invariant is equivalent to that global condition. Actual task steps and arbitrary
successful finite interleavings preserve it.

A separate law establishes the referent condition: if a modeled step leaves a
positive global strong-owner count for an object, it preserves that object's
input registry liveness bit. This prevents one task from retiring an object still owned
through a peer's occupied cell or independent copied value. It does not assert
that arbitrarily supplied strong handles were live initially; incoming values
and object allocation still require validity contracts.

Task selection changes only the selected ID. It preserves every task snapshot,
global owner count and event log. Every effectful ownership step reconstructs
its context from current shared state. A single shared event log orders the
atomic destruction observations; no suspension-time heap or liveness snapshot
is installed when a task resumes.

## Composed two-task witness

Task A localizes an object-bearing scalar. Task B receives a scalar alias and
retains a weak observer in a separate scalar. A separately chosen task copies
the object-reference value. A then exits its local scope. B's alias keeps the
temporary cell alive, and no destructor runs.

B releases the scalar alias. The temporary cell is tombstoned, but the independent
copied value keeps the referent alive. The final copied-value release retires
the object. B's next read of its weak observer sees undef from shared current
liveness. Both choices of final value-owning task are checked, and both model
final states satisfy global cell coherence.

The fixture captures the sending task's actual current cell, resolves later
operations through capture registers, and dispatches each step after selecting
its executing task. Numeric cell IDs appear only in closed postconditions and
initial bindings, not as substitutes for the sharing/read path.

Destruction observes the final releasing task's current binding (`base-a` or
`base-b` in the two branches). This is an explicit candidate async policy:
dynamic destructor context follows the logical task executing the final release,
independently of worker migration. Ordinary Perl has no built-in async contract
that establishes this cross-task choice. Destructors remain atomic observations;
awaiting, reentrancy, failure, resurrection and native race handling need further
semantics before this policy is a full runtime feature.

A counterexample intentionally omits peer value summaries. It leaves one global
strong value owner but nevertheless retires the registry and expires the weak
observer prematurely. Cell topology alone does not prevent this error. The
complete global count and the separate remaining-owner liveness theorem are
therefore essential.

## Costs, authority and remaining composition

Peer folds and list operations are executable specifications and may scan tasks,
holders and values during a step. The no-work selection law does not establish
efficient release accounting or end-to-end context-switch latency. A production
representation needs independently maintained holder/object counters and a
refinement/cost argument. COUNTERS now supplies that refinement for capture,
value copying and both release paths, with bounds on radix bookkeeping only. This chapter's
executor remains the scanning reference; other operations still need an
incremental implementation. The earlier radix registry bounds concern weak lookup
and justified retirement, not global owner-count computation.

`shareCurrent` explicitly admits sharing the sender's current scalar identity.
Low-level cell operations accept already resolved/admitted locations and values;
global topology is not a source access-authority proof. Capture summaries for
opaque callback code, general heap graphs, weak references to cells, task spawn
and teardown, ownership-transfer messaging and native atomic synchronization
remain open. The finite task set here does not implement those operations.
