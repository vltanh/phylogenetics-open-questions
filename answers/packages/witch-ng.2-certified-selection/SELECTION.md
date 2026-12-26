# Profile selection in WITCH-NG

[Section 7](https://doi.org/10.1093/bioadv/vbad024) suggests choosing a subset of the profiles to score for each query. The search question concerns both the retained candidates and their weights in the consensus. The normalization identity allows the search to omit scores that would contribute only to a common denominator.

The [literature](docs/LITERATURE.md) distinguishes greedy descent, proxy rankings, best-path search and Forward sums. The [statement map](docs/THEOREM_MAP.md) specifies the model for the counterexample and the sufficient conditions for exact selection.

The [implementation](implementation/README.md) shortlists subsets by shared words, with a fallback to exhaustive scoring. Theorem 16 bounds the effect of the discarded mass under fixed support counts. The search pays for routing even when every query falls back.
