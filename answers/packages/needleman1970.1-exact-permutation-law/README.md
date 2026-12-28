# Exact fixed-composition null distributions of optimal pairwise alignment scores

**Status: Verified duplicate of the main exact finite-law result.** The [canonical composition-frontier proof](variants/needleman1970.1-composition-frontiers/) covers the same one- and two-sided nulls. This formulation retains factorial normalization for labelled positions and the exact arbitrary-score oracle.
Catalogue: needleman1970.1 (1970, Section 3, p. 446). Source https://doi.org/10.1016/0022-2836(70)90057-4.

The exact counting recursion treats one- and two-sided fixed-composition shuffles and arbitrary deterministic scoring. A compressed row-profile DP implements standard global alignment and LCS.

- [Draft paper (LaTeX)](docs/paper.tex)
- [Lean draft](lean/ExactNull/Main.lean)
- [Palomar package](lean/palomar/ExactNull/)
- [Reproduction](checks/verify.py): python3 checks/verify.py. 450 tests passed.
- [Prior work audit](LITERATURE.md)

| Paper | Lean |
| --- | --- |
| Theorem 1 | ExactNull.count_exact |
| Theorem 2 | ExactNull.count_total |
| Theorem 3 | ExactNull.both_exact, ExactNull.both_total |
| Theorem 4 | ExactNull.oracle_exact |

The pinned Lean build, local axiom audit and default-kernel Comparator passed all five targets. The manuscript supplies the alignment recurrence and complexity arguments. The independent checker passed 450 exact histograms. For the AABB example, dividing the labeled counts by 16 gives the same 8, 22 and 6 distinct-pair counts as the [threshold supplement](variants/needleman1970.1-exact-permutation-score-law/). NanoDa replay is pending.
