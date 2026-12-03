# Consistent tree-child network estimation without a known reticulation count

A partial answer to `warnow2025.3`. It answers the Francis–Moulton branch
of the question. For their recombination–mutation model on rooted binary
tree-child networks whose root has no reticulation child, a bounded block
law identifies the rooted topology and reticulation count with both
probabilities unknown. A finite-grid estimator from overlapping block
frequencies is pointwise consistent. The proof covers all $0<p<1$ other
than $p=1/2$ and recovers $p$ whenever the reticulation count is positive.

[TeX](docs/paper.tex) and [PDF](docs/paper.pdf) compare the result with
Francis and Moulton, Theorem 6.1 and Corollaries 6.2–6.3, and check the
hypotheses of Alexandrovich, Holzmann and Leister's finite-block result.
The other three observation models named in `warnow2025.3` remain outside
the draft's result. The complexity is polynomial in alignment length for
fixed taxa and alphabet, with a large block dimension as the taxon set grows.

Run `python checks/verify.py` for exact checks of the emission match
probabilities and tensor transition eigenvalues.

## Lean and Palomar

The [standalone source archive](submission.zip) includes the proof draft,
pinned Lake project, Challenge, Solution, Comparator, metadata and
numerical checks. The repository copy is in [lean/](lean/). Lean compilation
and Comparator were deferred. See [proof inventory](docs/REPORT.md) and
[credits](docs/CREDITS.md).
