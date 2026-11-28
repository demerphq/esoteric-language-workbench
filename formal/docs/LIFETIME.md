# Deterministic destruction and weak references

Ordinary Perl releases objects when their last strong reference disappears.
The user explicitly requires preserving its deterministic destruction semantics.
Refcount-compatible logical ownership is therefore the baseline for this study.
Tracing GC cannot simply postpone observable destruction until a later scan.
The public Perl 5.44 `perlobj` and `perlref` manuals and independent probes are
used here; interpreter internals were not inspected.

The earlier allocation/root proofs establish address bounds and old-cell value
preservation. They do not establish object ownership counts, when a reference
is released or when `DESTROY` runs. These are separate proof obligations.

## Three different things to track

A cell handle can be retained so that a continuation may access it. A reference
value stored in that cell can strongly own an object. Persistent backing nodes
can keep implementation storage allocated. These are different relationships.
Multiple handles to one scalar cell do not automatically constitute multiple
strong reference values to its referent. Copying a reference value into another
scalar, however, creates another strong owner. Weak references preserve access
while the object lives without adding a strong owner.

Saved local state and suspended execution frames can retain real owners.
Moving such a frame between a cursor, call stack and worker must transfer those
owners without a temporary last release or duplicate acquisition. Proof logs,
retained historical versions and scheduler bookkeeping must not introduce extra
Perl-level strong owners merely because backing storage remains allocated.

The existing `CallbackPool` code-root descriptor is a set/list of potentially
accessible cell identities. It is not an object refcount map. Its write-access
descriptor is also distinct from ownership. The ownership layer must ultimately
connect scalar cells, reference values, aggregates, closure environments and
saved frames, rather than counting every root handle as a referent owner.

## Bounded checked model

`Lifetime.lean` adds a deliberately small ledger of direct reference-value
owner slots: the active slot, saved local values and escaped value copies.
Weak slots hold object identities without contributing to the strong count.
Repeated equal values count repeatedly. This ledger is a mathematical ownership
specification, not a proposed list scan on runtime assignment or context switch.
An implementation would maintain counts/ownership transitions incrementally.

Local entry transfers the active value's ownership into its saved frame and
installs the new value. It emits no destruction. Exit first restores the saved
value and removes its saved-frame occurrence, then releases the displaced
temporary. Consequently the saved owner is transferred without losing its
reference, and `DESTROY` sees the restored binding when the temporary's last
owner disappears. A surviving escaped value delays destruction until its own
release. Theorems relate these operations to exact count changes.

Destruction is represented as an invocation event recording the current slot
and weak-reference visibility. It is followed by weak-reference clearing.
This is an atomic abstraction of a nonresurrecting destructor whose only
observable action in the fixtures is printing those observations. It does not
execute arbitrary Perl `DESTROY`, model its implicit argument ownership or prove
that a destructor can safely await. Raw object IDs supplied to operations are
not a checked object allocator; a global no-reuse/no-fabrication invariant is
still needed before generalizing exactly-once destruction beyond the fixtures.

Administrative suspension/migration of an already retained ledger changes no
owner and emits no destruction. This is a local administrative law, not a full
ownership invariant for the earlier callback/shared-pool interpreters.

## Observed ordering

Probe 129 covers normal/exceptional local exit with zero, one or two escaped
strong value aliases, and an object retained only by saved local state. Exact
Lean output matches the independent Perl output. The exception cases explicitly
elaborate scope cleanup followed by a normal/caught marker; this is not a
source-level exception interpreter or a general destructor-failure theorem.
The saved object survives entry, temporary destruction sees the restored saved
object, and a subsequent overwrite destroys that saved object in the new context.

Probe 130 checks plain weak references, assignment from a weak reference into
a strong scalar, and weakening the last surviving strong alias. Crucially,
the weak reference remains defined inside `DESTROY` and becomes undefined
afterward in these nonresurrecting cases. A weak reference alone cannot delay
scope-exit destruction. A strong copy obtained through it can. Weakening the
last strong alias invokes destruction during that weakening operation.

The checked fixtures establish exactly one invocation for each temporary. The
weak ledger also proves that weak slots do not change strong counts, that a
copy from a live weak slot adds an owner, and that last release clears all weak
slots for that object after the invocation observation.

## Runtime consequences and remaining work

The core needs explicit logical strong/weak ownership operations and defined
release points. Host Rust `Arc` counts on shared backing structures cannot be
assumed to equal Perl-visible ownership. Deferred backing-memory reclamation is
possible only if it preserves observable destruction and weak-reference behavior.
The constant-work retained-continuation switch must not implicitly drop its last
owners; deliberate task teardown and scope cleanup pay their actual release and
destructor costs.

Next connect those ownership transitions to explicit callback environments,
scalar-cell lifetime and saved restoration frames. Then model destructor code
as an effectful call with its own localizations and failure rules. General
resurrection, weak upgrades during destruction, cycles, weak hash-key behavior,
global teardown and concurrent cross-task last-owner release need separate
contracts. Perl documents global destruction order separately; this study does
not promise a deterministic order for process teardown or racing async tasks.

Public language references:

- [Perl 5.44 perlobj: destructors](https://perldoc.perl.org/5.44.0/perlobj#Destructors)
- [Perl 5.44 perlref: circular references](https://perldoc.perl.org/5.44.0/perlref#Circular-References)

The installed public POD copies were read for this checkpoint.

Probe 131 separately records localization of a weak-valued scalar itself.
When the referent survives, restoration preserves weakness. When its last
strong owner disappears inside the block, destruction occurs while the weak
value is saved; the scalar later restores as undefined. The current ledger's
active/saved slots are strong/text values and do not model that operation.
Saved local frames must therefore distinguish strong from weak values and
participate in weak invalidation while buried. A separate weak observer of a
strong localized value does not establish this case.

The stable-state invariant requires every retained weak target to have a live
strong owner between modeled operations. Lean proves preservation by assignment,
entry/exit, capture/drop, weakening, weak copy and output. It excludes a manually
fabricated dangling-weak input from the live-weak-copy theorem. The atomic
invocation observation itself still permits weak visibility at zero external
strong owners, before clearing; arbitrary callback/resurrection behavior is
outside that abstraction.

General destructor execution also needs a different failure boundary from tied
restoration: the public `perlobj` destructor contract reports destructor errors
as cleanup warnings while continuing the surrounding computation. Reusing the
ordinary callback engine's last-error propagation without a destructor-specific
boundary would not establish that behavior. This rule is documented here and
is not yet an executable proof about arbitrary destructor code.

The subsequent WEAK-SLOTS construction now covers the unaliased weak-valued
local cases in 131 and the same-target case in 135, with a count-only bridge to
this strong ledger and a concrete generation registry. Probe 134 separately
shows that a captured reference can mutate the hidden saved scalar cell; that
case remains outside both value-only models. See ALIASES for that distinction.

CELL-OWNERS now supplies the selected stable-cell alias/ownership composition
for 134 and the new 136 comparison. It distinguishes cell holders from the
reference values inside occupied cells and proves actual final-state topology
consistency. Arbitrary object graph ownership and task/callback composition
remain separate from this bounded extension.
