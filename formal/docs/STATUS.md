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
value interference. Sixteen original ordinary-Perl probes were captured from
the installed mainline 5.44.0 executable; four explicitly elaborated Lean
observations match their recorded streams.

Next complete the full-scope coverage/assumption documentation and independent
Astra review. In particular, generic place/provider interfaces do not prove
array-shape updates, every magical variable, arbitrary tie callbacks or native
singleton virtualization. Cost bounds use a handle-based RAM model and exclude
GC, provider callback work and OS scheduling. They are not wall-clock results.
