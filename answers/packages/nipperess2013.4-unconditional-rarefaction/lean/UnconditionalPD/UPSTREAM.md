# Reused infrastructure

`SubsetCounting.lean` adapts the generic `split_fiber_card` proof from
`mccoy2013.1-bwpd-rarefaction/covariance/lean/Rarefaction/Main.lean` in
PR #62, remote commit `a9137f0dab606ad55896530244aa5a804f7929a9`.
That proof originated with PR #7. The import and namespace are changed;
the labelled-subset bijection and mathematical argument are preserved.
The `sum_count` proof in `Counting.lean` is the same standard fiberwise-sum
argument used in the predecessor's `Split.lean`, adapted to this namespace.

PR #62: https://github.com/vltanh/phylogenetics-open-questions/pull/62
PR #7: https://github.com/vltanh/phylogenetics-open-questions/pull/7

The dependency pins and enforcing audit-script scaffold are adapted from
`fischer2025-perfect.3-fixing-taxon-extremum` at main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. The audit's module inventory,
theorem targets, namespaces and result labels are specific to this project.

Reuse does not transfer any historical kernel-check status. **Every proof in
this package is being delivered as an uncompiled draft.** The new result is
about unconditional original-sample covariance, not the conditional BWPD
variance treated by the predecessor.
