# Testing quartet compatibility with arbitrary missing entries

The [manuscript](docs/paper.pdf) addresses the question in [Lin, Section 7, p. 23](https://arxiv.org/abs/2608.00987v2). Each cell query returns one resolved split or the missing symbol for a specified four-set. The mask is fixed and arbitrary.

When distance is the fraction of all cells that must change, the manuscript gives a nonadaptive one-sided tester with a query bound polynomial in inverse distance and independent of the taxon count. The same samples estimate distance and report density. For distance measured only among reports, a density floor supplies a query bound. Sparse instances can require an adaptive tester to query a constant fraction of the entire table, even at a reported-cell distance of one third. The exact sample optimizer can take exponential time in the sample size.

[Chang, Lin and Rossmanith](https://doi.org/10.1016/j.ipl.2013.08.006) use the same full-grid normalization under a bound on missing entries. The [full-table companion manuscript](https://github.com/vltanh/phylogenetics-open-questions/blob/df4ef26a84f873bc4a83982f8443e6a34787f555/answers/packages/lin2026-strong.4-tolerant-quartets/docs/paper.pdf) gives the shared bounded tree templates and virtual-copy transfer via [Bernasconi et al., Theorem 3.3](https://arxiv.org/abs/2608.00203v1).

## Checks

Run `python3 checks/verify.py` for the exact scoring, duplicate-position handling, expected report density, and sparse-gadget incidence checks. See the [review](docs/REPORT.md) for the mathematical scope.

The [Lean theorems](lean/MaskedQuartets/Verified.lean) cover score attainment, compatibility at zero distance, the density-floor and ratio bounds, and the decision-disagreement probability under a shared mask and a fixed budget. The manuscript proves the template and sample-score estimates, amplification, exact scoring recurrence and sparse-instance construction. With the pinned Lean and Mathlib dependencies, run:

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
