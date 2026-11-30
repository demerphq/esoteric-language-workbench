# Can ordinary Perl support efficient async `local`?

This branch studies that question independently of the paused Rust compiler.
The target is ordinary pure Perl, with Perl 5.44.0 observations. It does not
assume XPerl behavior or copy interpreter internals.

Start with `docs/DESIGN-FRAMEWORK.md` for the current design, checked scope,
thread implications, costs and implementation handoff. The HTML review places
that overview before the detailed proof chapters. The framework has 2,394
audited declarations, 69 live probes, 53 executable comparisons and independent
native two-worker overlap evidence; full language and native parallel-memory
refinement remain explicitly separate.

A shareable two-page overview is in `docs/EXECUTIVE-SUMMARY.md`. Run
`make formal-summary-pdf` to build its standalone HTML and two-page A4 PDF
under `build/perl-local-executive-summary.*` using Pandoc, groff and pdfinfo.

The checked result so far distinguishes two architectures. Installing each
continuation's localizations into singleton global slots needs at least N slot
writes when N independent places differ, and replayed tied callbacks can be
observable. Retaining a continuation's own view and cleanup roots permits a
constant-work selector switch in the stated handle/RAM model. A concrete
persistent radix view copies only the changed key path, not the global heap.

This is not yet a proof that every Perl localizer has a faithful implementation
through that interface. Container aliases, array reindexing, deletion, typeglob
aliasing and magical/tied effects are explicit coverage obligations. Read
`docs/MODEL.md` for the distinction between proved facts and unmodeled behavior,
`docs/COVERAGE.md` for the full-scope audit, and `docs/STATUS.md` for the handoff.

## Run

Lean is pinned in `lean/lean-toolchain`, with no Mathlib dependency:

```sh
cd formal/lean
lake build
cd ../..
perl formal/tools/oracle.pl integrity --output formal/evidence/perl-5.44.0.json \
  --model formal/lean/.lake/build/bin/localExamples
perl formal/tools/oracle.pl check --output formal/evidence/perl-5.44.0.json \
  --perl "$HOME/perl5/perlbrew/perls/perl-5.44.0/bin/perl"
```

The fifty-three executable comparisons cover four elaborations of sequential
scalar examples, one nested hash-entry example, two structural-array examples
and five tied-hash protocols, including nested cleanup failures, plus the lexical
hash element changing from an array reference to a hash reference and a nested
version with alias mutations, deletion/reinsertion and unrelated edits, plus
fresh allocation with captured old/temporary/replacement cells and deep-path
ancestor rebinding, mixed hash/array topology changes and signed array-element
restoration with escaped references, and alternating hash/array cleanup at a
catch boundary, effectful cleanup observing/mutating ordinary scopes, and tied
entry/installation failure with an identical older cleanup, and reentrant
callback ordinary locals with nested catch and rethrow, deterministic
local destruction with escaped value aliases, and weak-reference lifetime, plus saved weak-valued locals and same-target
weak/strong restoration, writable saved scalar cells and cell aliases versus
independent object-reference value copies, plus array restoration destruction
after negative-index growth, positive-index shifting and void removal of a
temporary, plus typed mixed-path capture, parent rebinding and nested hash/array
ownership, plus bounded frame-owned target lifetime with actual parent-hash
teardown, hash-alias/self-assignment/liveness controls and escaped bar-cell
aliases with direct reads and both cleanup orders, plus writable escaped cells,
independent copied array values, reinstallation and immediate sole-owner write
destruction, plus an escaped array-element cell surviving array destruction and shared
parent-cell aliases dereferencing the caller's localized array view, and
writable parent overwrite/frame retention/reinstallation/self-assignment,
and a joined mixed hash/array execution with actual saved-cell mutation and
frame-only final array ownership.
Later comparisons add real callback argument/return ownership, structural
removal with escaped/duplicate cells, removed scalar versus referent weak
identity, and physical-position length staging with sparse prefix removal.
The remaining sixteen probes document ordinary Perl
behaviors outside those models.
Async examples are Lean-checked constructions;
ordinary Perl provides no built-in async/await oracle for them. No Lean result
is generated from the Perl outputs.

`make formal-test formal-oracle formal-review` runs the Lean build, all-theorem
axiom audit, independent observation checks and an offline review document.
Open `build/perl-local-async.html` for the combined readable view. The audit
covers 2079 named theorems and accepts only Lean's standard `propext` and
`Quot.sound` dependencies; no custom axioms or admitted proofs are used.

Effectful callbacks retain their in-flight state across suspension. For every
terminating callback-machine run, Lean connects the actual request/completion
trace to the protocol proof, including cleanup order and the final exception.
The explicit localization protocol now derives its own restoration obligation:
preparation failure arms none; installation failure skips the body but still
restores; completed bodies run their saved restoration, including nested cases.
See `docs/CALLBACKS.md` for the theorem and its remaining boundaries.

The user's `my %foo = (bar => [1,2,3]); local $foo{bar} = {a => "b"}`
case now has a direct typed-aggregate construction with two retained task views,
concrete radix access and arbitrary selector switching. Read
`docs/LEXICAL-HASH.md` for the identities, costs and limits.
The nested extension restores one raw override in the current view, preserving
unrelated edits and inheritance from the base. It proves that arbitrary peer
operations preserve a suspended task's view and frames, while allowing shared
reference values to change.
The allocation extension uses a shared supply and proves freshness for all
modeled task roots through arbitrary command interleavings. Ordinary absent
hash-entry assignment now creates a fresh cell; existing undef keeps its cell.
Existing hash-reference paths of arbitrary depth now resolve to a captured
canonical target. Parent rebinding cannot retarget its restoration; the
conditional traversal bound depends on path depth and key width, not graph size.
Mixed paths now use a separate array shape view of scalar-cell handles.
Array-element restoration re-evaluates its saved signed selector against
current shape; it does not restore a whole snapshot or fixed old position.
See `docs/MIXED-ARRAYS.md` for results and substantial remaining array bounds.
The ordinary hash/array providers now compose through one authoritative tagged
cleanup stack. Partial unwind preserves the actual completed prefix and pending
suffix; finite pause/resume schedules preserve the entire work state. Read
`docs/UNWIND.md` for depth-bounded catch examples and integration limits.
The unified pool now preserves every task's modeled roots under arbitrary
command interleavings. Fresh allocation preserves all older cell contents,
including a cell reachable only from a suspended peer's saved array frame.
See `docs/POOL.md` for the shared-frontier proof and extension policies.
A prepared mixed stack now runs resumable cleanup callbacks alongside ordinary
restoration. Older cleanup consumes the callback's actual post-state, including
mutations before a throw. Dispatch/completion correspondence and full-state
suspension laws are checked; see `docs/EFFECTFUL-UNWIND.md` for the source
general preparation, reentrancy and callback-root bounds that remain open.
The explicit full-method tied-hash entry now saves and atomically arms its own
frame before installation starts. Its actual first cleanup completion refines
the earlier one-scope protocol even when older requests/labels are identical.
See `docs/ENTRY.md` for the scope and remaining source/reentrancy contracts.

Reentrant callback bodies now create ordinary hash/array locals and invoke nested
callbacks through an interpreter adapter. Exact frame history and restoration
obligations are preserved by the actual outer cleanup engine. Read
`docs/REENTRANCY.md` for the nested-throw/suspension witness and limitations.
`docs/CORE-DESIGN.md` translates the study into a candidate VM/heap/scheduler
architecture and identifies the remaining decisions before a runtime experiment.

Effectful cleanup now has a shared-pool construction with explicit provider
root and write-footprint contracts. A closed first-order return continuation is
the sole root of a cell across peer allocation and actual resumed dereference;
a stale-snapshot counterexample fails root safety. See `docs/CALLBACK-ROOTS.md`
for the checked results and the general-closure/GC boundary.

The user requires Perl-compatible deterministic destruction and weak references.
A bounded direct-owner ledger now checks saved-owner transfer, alias multiplicity
and destruction observations before weak clearing, with independent Perl probes.
Read `docs/LIFETIME.md` for the distinction between allocation roots, logical
strong owners and physical backing storage, and the remaining integration work.

Saved weak values now have a generation-tagged representation and executable
comparisons. A concrete radix registry refines eager clearing without visiting
saved frames; read `docs/WEAK-SLOTS.md` for its costs and generation assumptions.
`docs/ALIASES.md` tracks topic, argument, captured-cell and other alias families.
Their new probes remain observations where a source/cell refinement is missing.

Stable scalar-cell ownership now connects writable saved-cell aliases with
strong/weak contents. Duplicate cell handles and copied object-reference values
have distinct ownership effects, checked against probes 134 and 136. Read
`docs/CELL-OWNERS.md` for the topology invariant, actual captured access paths
and the remaining task/callback integration and performance obligations.

Scalar ownership now composes across a fixed finite task pool using current
shared cells/liveness and read-only peer summaries. Checked interleavings keep
peer-held cells and values alive; a separate law prevents retirement while a
global owner remains. Read `docs/CELL-POOL.md` for the two-task examples, proposed
async destructor context and the distinction between selection and release costs.

The entire bounded scalar command language now maintains concrete radix
counters without enumerating peer holdings. Any finite mixed schedule of
capture/copy, release, write, local entry/exit and output refines the scanning
model and keeps both tables exact. Read `docs/COUNTERS.md` for self-assignment,
restored weak bindings, peer-retained temporaries and the limits of the path
bounds. The bounded element and array joins follow below; callback ownership,
source access authority, general graphs and native synchronization remain open.

Element views now join scalar ownership in a fixed two-place/task model.
Localization, point restoration and structural rebind maintain an exact ledger
of live bindings and saved frames against actual radix lookups. Old aliases
and escaped temporaries survive appropriately, while hidden base metadata
does not pin an unneeded cell. Read `docs/ELEMENT-OWNERS.md` for the checked
identity/lifetime boundary. The dense-array join follows below; combined
hash/array ownership and actual mixed-path capture remain open.

Signed array shapes now join the same ownership counters for one admitted
array per task. Restoration releases the cell displaced at the current
selector, which can differ from the original temporary. Probe 137 checks that
destruction ordering against the native model executable. Read
`docs/ARRAY-OWNERS.md` for positive/negative selectors, peer aliases and costs.
The mixed-path join below supplies one typed heap and one restoration stack;
its container-lifetime assumption remains explicit.

The bounded mixed join is now checked on one scalar heap and one tagged stack:
`local $foo[1]{bar}[2]` captures the final array before an ancestor is rebound.
Successful exit restores that captured array and preserves other array shapes;
probe 138 agrees with the native executable. Aggregate roots are flattened only
in a proof projection, keeping point operations free of a runtime ledger census.
The five admitted containers have explicit permanent strong aliases. Read
`docs/MIXED-OWNERS.md` for the proof and peer example, and
`docs/TARGET-LIFETIME.md` for the bounded lifecycle component.
`docs/PARENT-RELEASE.md` joins actual parent-hash teardown to that lifetime and
proves reachable text-cell topology and parent-edge agreement.
`docs/BAR-CELL-ALIASES.md` joins read-only escaped scalar cells to that cascade,
preserving hash/cell/array counts and matching direct alias reads and destruction
orders. `docs/WRITABLE-ALIASES.md` adds writes and independent copied values,
preserving the captured local target across replacement and copy reinstallation.
`docs/VIEW-LIFETIME.md` adds a bounded shared arena with separate task-relative
views, exact child-holder counts and actual final-releaser observations.
`docs/VIEW-ADMISSION.md` adds explicit dynamic admission from an authorized
unlocalized donor and weak reacquisition, preserving escaped cell identities.
Fresh admission discards prior structural edits; an active weak upgrade keeps
its current view even when a local frame is its only owner. The dynamic
parent-edge/mixed-view heap and native storage costs remain open integrations.

`docs/SHARED-PARENT-VIEW.md` joins a single shared scalar's stored strong
reference to dynamic task views. Reader aliases count as cell holders; actual
reference copies add array owners. Parent-alias dereference selects the caller's
local view. Final cell versus task release has explicit, checked finalizer-view
policies. `docs/WRITABLE-PARENT-VIEW.md` adds occupied plain contents,
overwrite-triggered destruction, same-cell assignment and actual-copy
reinstallation while preserving task-local scopes. Different replacement
objects, hash teardown and mixed hash/array cleanup remain open.

`docs/MIXED-LIFETIME.md` joins mixed cell identity and frame-owned destruction
in one heap and stack. Both actual cleanup points have checked ownership, and
probe 149 compares their observations. The admitted joined command set now has
universal preservation, and the structural adapter composes guest publication,
total protected cleanup and quiescent two-task switching. A length-only staged
adapter now compares sparse prefix removal without retaining an old owning
array. Independent-owner release now compares all24 cases of probe161 using
ordinary current length after completed mutation. General callback reads of
array contents, full negative-selector retention,
general graph teardown and native parallel protocols remain obligations.
An opt-in observed5.44 retention carrier now handles negative underflow and
compares the165 older-scope restoration control and164 post-exit scalar writes.
The162 negative threshold matrix now also compares all30 cases. The peer-dependent suspended finalizer and two-target overlap now execute on
one current heap; the supported current async kernel now has generic
complete Valid preservation and successful-prefix composition.
`docs/WORKPLAN.md` tracks completion criteria across the remaining coverage,
callback, storage and parallel-execution work.

A real last-owner finalizer now waits for a peer task to read its own local,
write a shared scalar and reply. The runtime-free owner capsule resumes on the
current heap at its saved PC, preserves its local/readonly argument and then
retires the weak target once. Full boundaries derive from the initial heap;
this proposed async witness has no ordinary-Perl oracle. Read
`docs/ASYNC-FINALIZERS.md` for the checked slice and native experiment and limits.

The actual default guest trace applies to either target from the original heap,
with every phase Valid and an observed PC-1 request capability. Current callback
steps support extra scalar aliases and all three finish outcomes. Public peer
pop handles holes, raw weak values, surviving owners and genuine fresh child
entry while preserving the exact parked owner and saved return authority.

Every successful prefix of the six supported actions (start, tick, request,
peerPop, reply and guarded resume) preserves complete current-state Valid.
Request authority and ownership classification come from the actual calls;
callers do not assume intermediate validity. Guest structural actions, arbitrary
callback bodies and full source/provider and parallel-backend refinements remain
explicit implementation gates. The independent two-worker overlap, its five
tests and two discriminating guard mutants are documented in ASYNC-FINALIZERS.
Start with DESIGN-FRAMEWORK for the reviewed architecture and handoff.
