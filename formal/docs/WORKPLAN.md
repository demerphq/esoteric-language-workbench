# Completion plan for the async-local design framework

The user requested continued work through the outstanding obligations. This
plan tracks dependencies and acceptance evidence; a checked bounded example is
progress, not completion of the entire language. Ruperl remains paused. Work
continues in this branch, with Astra-high providing planning and proof review.

## Dynamic mixed storage and cleanup

Join actual hash-entry cells and array elements in one scalar table, one object
registry/counter and one tagged stack. Hash frames retain saved cell identities;
array frames retain captured target identity, signed selector and saved cell.
Hash frames must not also count the saved cell's referent as a separate owner.
The containing lexical hash can initially remain explicitly retained.

Acceptance starts with the actual two-pop witness: an outer array local, an
inner hash-entry local and a write through an escaped original cell. The inner
pop restores the mutated cell while the array frame remains live. The outer
pop restores the captured array before final destruction. Check ownership at
both intermediate and final states, not just a matching output string.
Then establish preservation for the admitted command set, multiple tasks,
parent/hash teardown and object-valued children without permanent pins.

## Access and view lifetime

A loaded reference supplies identity; dereference selects the caller's view.
Admission, ordinary structural mutation and view retirement must jointly
preserve sequential source behavior. Temporary copies cannot silently discard
previous structural edits while another shared parent still owns the object.
Either maintain an explicit task/object association or define and verify a
source-compatible commit policy. Association child retention, cycles and final
reclamation require their own ownership accounting and costs.

Extend actual lvalue/RHS ordering, argument and topic aliases, weak copying,
whole aggregates, slices, holes, deletion, globs and special providers. Every
coverage row needs an observation, an elaboration/contract and its checked
scope; a generic provider interface alone does not discharge those instances.

## Effects and cleanup

Join callbacks to actual frame creation and a complete continuation-root
inventory. Prove interruption/cancellation contracts, reentrant destructor
observations, exception behavior and resurrection at real release points.
Preserve changes made before throws. Maintain one authoritative cleanup order
and retained unsupported suffix; do not replay callbacks on task switching.

## Native storage and parallel execution

Bound selector switching, keyed access, admission, allocation, restoration and
teardown separately. Replace specification list/task-function histories with
native data structures and test representative workloads. A constant-time
selector theorem does not establish cheap admission or whole-object cleanup.

Model atomic publication, ownership acquisition/release and weak upgrade on
parallel workers, including worker migration and finalization races. Explicitly
account for shared physical backing versus logical Perl owners. Define actor
transfer, sharing and fork policies independently of legacy Perl ithreads.

## Finish criterion

The final deliverable is an auditable design framework: a cohesive storage and
execution model, checked composition laws, explicit language-provider coverage,
sequential oracle evidence, parallel protocol contracts and justified cost
bounds/native evidence. List any remaining hypotheses honestly. Do not call
full Perl fidelity or native thread safety proved while the relevant coverage
rows or protocol obligations are still open.

Joined-executor preservation matrix: observer setup, selector switching,
parent capture, hash entry, array entry, captured writes and both pops are
universally checked for successful operations. Their finite-schedule fold also
preserves the complete invariant, including every successful prefix. The two actual cleanup points
in probe 149 have checked state invariants independently of those generic laws.
The release machinery now has generic occupancy, total positive-inventory batch
cleanup, remaining-owner protection and five-field pending-release Boundary
proofs. Both actual final-pop phases in 149 instantiate them. Enclosing scope
preservation must still restore all frame and role fields of public Valid.

Finalizer planning now has an explicit ticket/argument-cell proposal in
FINALIZATION-PLAN. Automatic argument cells are read-only and have an invocation
holder independent of mutable @_ entries. Ordinary strong ownership then
explains value rescue versus escaped-cell rescue. This planning evidence is
not yet a tracked oracle comparison or a proved callback implementation.

Structural acceptance evidence is now tracked in probes 151 and 153 and
STRUCTURAL-PLAN. Positive restoration can recreate holes after array clearing;
negative out-of-range restoration has a separately observed 5.44 lifetime
quirk that remains an explicit fidelity question. Probe 152 tracks automatic
argument-cell ownership/read-only controls for the proposed finalizer layer.
Probes 151 and 153 remain oracle-only. Probe 152 now has a joined
finalizer execution comparison and exact concrete ownership certificates.

The joined finalizer checkpoint uses the existing last-owner release and heap,
with real invocation/argument/local roots, read-only scalar identity and actual
rescue releases. Probe 152 now compares its observations. Next establish a
public callback instruction cursor, ticket/releasing-task/view alignment and
prefix ownership preservation; an identity pause alone cannot prevent body
instruction replay on resume. Structural deletion should then use that same
release path before persistent storage optimization and peer visibility work.
