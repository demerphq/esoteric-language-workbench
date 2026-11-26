# Formal study handoff

Branch `codex/perl-formal-semantics` was created directly from workbench `main`
at af8e3a35e199273d47252e1979bbada465e4922e. Ruperl remains paused and unchanged.
The user's question is efficient support for the full scope of ordinary Perl's
`local` across async/await and generators, including deeply nested elements and
aliases. A package-stash-only model is insufficient.

Lean 4.36.0 is installed and has checked the scalar operational kernel,
suspend/resume and unwind laws, inter-task binding/noninterference conditions,
a generic view/cleanup-preserving selector, pure canonical-place alias laws,
a persistent radix tree's path-copy/lookup bounds, and a lower bound against
materializing N independently changed singleton slots. Closed examples include
out-of-stack-order task resumption, cancellation delivery and shared-reference
value interference. Seventeen original ordinary-Perl probes were captured from
the installed mainline 5.44.0 executable; five explicitly elaborated Lean
observations match their recorded streams.

The coverage/assumption documents now separate those results from full-scope
obligations. A stronger ordinary hash-entry refinement covers arbitrary finite
entry edits, including deletion/replacement, unrelated changes and rebinding
the nested parent path. Radix point updates agree at both changed and unrelated
keys; K updates construct at most K(W+1) path nodes. Allocation bounds make
next-cell freshness conditional on well-formed binding locations. Exception
output uses actual model lookups, captured registers and termination phase.

All 70 named theorems pass an actual checker/axiom audit: only standard
`propext`/`Quot.sound` dependencies, with no custom axioms or admitted proofs.
`make formal-test formal-oracle formal-review` succeeds. The offline review
is `build/perl-local-async.html`. Astra independently reproduced the first
clean-archive build and its observations; expanded-bridge review follows.

Next refine structural arrays and effectful providers, while specifying the
inter-task binding conflict and generator dynamic-parent rules. Generic
place/provider interfaces do not prove every magical variable, arbitrary tie
callback or native singleton virtualization. Cost bounds use a handle-based
RAM model and exclude GC, provider callback work and OS scheduling. They are
not wall-clock results. No complete full-Perl/async-local theorem is claimed.
