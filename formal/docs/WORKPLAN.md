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

Current joined-executor checkpoint: all seven successful commands preserve
full Valid, and finite schedules preserve every completed prefix. Separate
Safe selector provenance is preserved; from valid empty initial stacks every
completed admitted program can unwind its selected task completely. This
remains a fixed-shape, plain-child, retained-containing-hash result.

The finalizer now enters through the actual frame release, uses the shared
arena/counters and real read-only invocation/argument/local roots, and routes
rescue drops through the same dispatcher. Probe 152 has an elaborated
observation comparison and eighteen concrete exact ownership certificates.
Generic callback-entry ownership is checked independently of those examples.

A public callback cursor now carries code, position, ticket and releasing task.
Successful finite scheduler traces advance exactly by their executed ticks;
pauses and resumes retain code, roots and next instruction. Actual no-rescue,
value-rescue and cell-rescue programs exercise it, including pauses after a
copy and after clearing a localized argument. Actual prefix/end boundaries
check ownership, ticket/view/invocation alignment and fresh history.

Next prove ownership and alignment for arbitrary supported callback prefixes,
normal return totality and generic no-rescue observational refinement. Then
route structural child release through that protocol before optimizing
persistent storage and defining peer structural visibility.

Structural probes 151 and 153 remain oracle-only. Positive restoration can
recreate holes after clearing; negative out-of-range restoration has a 5.44
retention-through-END quirk requiring an explicit fidelity decision. See
STRUCTURAL-PLAN. Source elaboration, general graphs, exceptions/cancellation,
provider coverage and native parallel/cost obligations remain as above.

Callback accounting before return is now universal: each supported successful
body instruction, actual tick and successful scheduler prefix ending before
return preserves Ownership. Next transport full alignment and the admitted/
plain-child domain, then prove return totality and generic no-rescue refinement.
The target-only foreign-child counterexample makes the domain premise explicit.

The public callback boundary now includes payload admission, plain children,
extended argument/capture-role separation, read-only bounds and bidirectional
native view retirement. Generic entry/local-entry/domain transport and completed
native ownership projection are checked. The lost-retirement control is rejected.
Next transport the stronger domain/alignment through arbitrary body prefixes,
then prove normal return totality and generic no-rescue observation refinement.

Full public callback-body preservation is now checked through arbitrary
successful pre-return scheduler prefixes. Next prove normal return with explicit
argumentFrames = []: total argument clearing, invocation drop, rescue/death
split, canonical/private retirement and native ownership reentry. Then provide
actual finite argument-local unwind to discharge that precondition. Generic
no-rescue observations and the structural/multi-object/parallel work follow.

Balanced normal return is now proved total. Next prove the full public invariant
for that same returned state and finish tick, then actual finite argument-local
unwind to remove the balance precondition. ReturnReady retains the active ticket,
releasing task and private retirement while all internal argument holders are
removed; completeEpisode then handles both rescue and final retirement.

Full normal-return preservation and actual finish integration are checked.
Balanced finish is total, and all three 152 controls instantiate generic body
and finish preservation. Next implement finite actual argument-local unwind
and join it to finish, removing the balance precondition. Then continue generic
no-rescue refinement and the structural/general graph obligations above.

Actual finite argument-local unwind now discharges finish's balance premise.
Full normal finish is total, all successful callback scheduler traces preserve
WellFormed, and nested local/clear/automatic-return reaches native Valid. The
cleanup loop is one atomic tick with work proportional to pending frames;
preemptible cleanup remains separate. Next generic no-rescue refinement and
structural/general graph composition remain outstanding.
