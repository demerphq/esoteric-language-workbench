# Planning: authoritative structural array storage

This chapter records acceptance evidence and proposed design constraints.
It is not a proved extension of MixedLifetime. That executor admits only
length-preserving local replacement and restores its selected private view
before releasing a frame owner. Its canonical inventory and disposable private
view cannot be generalized to arbitrary structural mutation without redesign.

## Observations that separate plausible designs

Probe 151 checks ordinary Perl 5.44.0 independently:

- Void splice destroys the removed last-owned child immediately even when a
  second scalar still references the containing array.
- Push inside an element local survives cleanup: a,b,c becomes a,b,c,d.
- Localizing index 1, shifting, then leaving yields temp,saved. Void pop then
  destroys saved immediately, while temp remains at position 0.
- Clearing the array under positive index 2 localization recreates length 3,
  holes at 0 and 1, and the original value at position 2.

The shifted case rejects restoring the original sequence wholesale. Its final
pop rejects retaining the old saved value in a hidden owning canonical slot.
Restoration changes the current target selected by the captured signed index;
it does not necessarily remove the original temporary from its moved position.
A stable position identifier alone therefore cannot implement restoration.

## Shape and lifetime are distinct observations

Probe 153 records a version-specific ordinary Perl 5.44.0 boundary. Clearing an
array during positive index-1 localization restores length 2 and retains the
saved object until the array is cleared again. Under negative index -2 local,
cleanup leaves length 0 without a warning or exception. The weak observer of
the saved object nevertheless remains live after array clearing, lexical exit
and END. Its destructor runs during shutdown.

This is an observed quirk/open fidelity question. It is not evidence that
normal local semantics require an unbounded hidden owner, nor permission to
silently destroy the value at pop while claiming exact 5.44 equivalence.
The provider must record restored shape and saved-value retention separately.
The existing fixed-shape totality theorem does not cover either extension or
this negative out-of-range case.

## Required architectural extension

Use an authoritative current sequence for ordinary structural edits, explicit
local exceptions and one tagged restoration ledger. Avoid an owning stale base
that can retain deleted guest values. Distinguish object identity, scalar-cell
identity, signed restoration selectors and physical sequence-node identity.
When structural edits move a temporary, it can remain a live array element
after its local frame has been consumed. Saved-cell holders transfer into the
actual restored position; escaped aliases retain the same scalar identity.

Task/object associations must have an explicit policy for ordinary shared
edits, inherited selections and retirement. A per-task private root is not
allowed to lose sequential pushes when its final local exits. A shared base
must not accidentally own obsolete values merely to supply inheritance.
Peer visibility/conflicts require a stated async policy and checked interleaved
examples; ordinary Perl supplies the single-task constraints, not that policy.

Compressed persistent nodes are a possible storage refinement. Root aliases
may retain one physical node without acquiring every descendant cell again.
Prove equivalence of live scalar cells to logical reachability, not equality
of physical support counts to per-view root multiplicities. Count each occupied
scalar's strong payload once, independently of how many views or aliases can
reach it. Charge path copying and reclamation to mutations/retirement; switching
still selects an existing context. No cheap-spawn or native parallel claim
follows until this refinement and its synchronization protocol are checked.

## Acceptance before widening the claim

Add actual holes, extension and deletion/restoration actions; prove their holder
and payload transfers against the common scalar arena. Compose object-valued
child release with the actual finalizer protocol. Compare the shifted temporary,
last-owned removed child, escaped saved cell and nested mixed-frame cases.
Separate any explicitly chosen departure from the observed negative-index
retention quirk. Preserve the old fixed-shape theorem as a precise subset.
