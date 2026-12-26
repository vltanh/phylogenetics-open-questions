# Status

- **Original question `yang2011.1`: Partial.**

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Established

The exact ordinary-Fitch root accuracy on the complete four-leaf equal-edge tree
has a cubic sign criterion. For alphabets 2 through 122 and interior edge parameters, Fitch strictly outperforms each single leaf. For every alphabet of size at least 123, Fitch is strictly less accurate at `x=1/12`. The four-leaf cutoff is
sharp, and the fixed-retention large-alphabet deficit has a quantitative bound.

## Still open in this work

1. Eventual finite-height single-leaf dominance at a fixed alphabet and fixed
   edge probability. The weaker limiting baseline comparison is already known
   from Herbst, Li and Steel (2019), Corollary 3; see the continuation audit.
2. Its separate unambiguous-accuracy crossover conjecture.
3. The smallest alphabet that permits a counterexample at any complete-tree
   height.

The canonical-history representation is explicit in the Lean statements. The
paper's relabeling/counting interpretation and convergence interpretation of the
quantitative bound have the precise boundaries listed in COVERAGE.md.

The [continuation audit](docs/continuation-audit.md) records the prior limiting
bound and why the infinite-alphabet-first calculation does not settle the
source’s order of limits.
