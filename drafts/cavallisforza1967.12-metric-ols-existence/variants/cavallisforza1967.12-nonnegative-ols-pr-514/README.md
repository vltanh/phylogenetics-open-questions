# Nonnegative ordinary least squares on phylogenetic trees

**Catalogue:** cavallisforza1967.12 (1967, p. 564).
**Mathematical status: Claimed**, subject to independent review.
**Lean status:** the pinned build and local axiom audits passed for all eight targets. The manuscript supplies the graph-theoretic instantiation.

## Main result

For every finite pseudometric, a globally optimal nonnegative least-squares tree exists. Contract its zero internal edges. Every binary refinement with zero new edges is an unconstrained ordinary least-squares (OLS) optimum on its topology. Thus exhaustive search over ordinary OLS fits with negative fits rejected is exact for the globally nonnegative objective. Strict triangle inequalities force all optimal pendant lengths positive.

This answers the 1967 question for metric inputs; for general dissimilarities there is a three-taxon counterexample. For the Euclidean quartet with within-pair distances 2 and cross distances 3/2, the signed optimum is 0 and the nonnegative optimum is exactly 1/4 under the unordered-pair sum of squares.

This variant derives the normal equations directly from a fully nonnegative fit. The local residual-block proof handles zero pendant lengths using the triangle inequality. Earlier variants derive the equations from an optimum with free pendants. [Residual argument in #492](../cavallisforza1967.12-nonnegative-ols/README.md), [balanced projection in #515](../cavallisforza1967.12-balanced-least-squares/README.md).

## Literature audit

- Original question: Cavalli-Sforza and Edwards (1967), p. 564, https://doi.org/10.1111/j.1558-5646.1967.tb03411.x.
- Felsenstein (1997), constrained fixed-topology least squares, https://doi.org/10.1093/sysbio/46.1.101.
- Bryant and Waddell (1998), fast fixed-topology OLS, https://doi.org/10.1093/oxfordjournals.molbev.a025863.
- Hosseini and Wormald (2022), local NNI sign results and nonnegativity heuristics, https://doi.org/10.1002/net.22090. Their local results do not establish the global refinement theorem.
- Targeted catalogue, repository code and all-state PR searches for the exact ID and negative branch terminology returned no prior draft. Literature searches for global topology OLS nonnegative fits, rejection, and refinement did not locate the theorem. This is a search result, not a guarantee of novelty.

## Files and theorem correspondence

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 2 (residual blocks) | block_zero |
| Lemma 3 (one-sided variation and OLS) | one_sided, orthogonal_min |
| Theorem 1 (algebraic implication of local certificates) | refinement_ols |
| Theorem 1 (strict inequalities contradiction) | strict_obstruction |
| Proposition 4 (nonmetric obstruction) | triple_negative |
| Proposition 5 (sharp Euclidean gap) | quartet_gap, quartet_attained |

The manuscript derives the algebraic hypotheses from tree topology and global optimality and proves compact attainment and the Euclidean embedding. The quartet argument uses the four-point inequality. The local audit found only `propext`, `Quot.sound` and `Classical.choice`. All six Euclidean pair distances and the example’s exact loss were checked independently by enumerating the 32 possible sets of nonzero edges on each of the three quartet topologies. Comparator and NanoDa validation remain pending.

## Reproduction

- docs/paper.tex: manuscript source (latexmk -pdf paper.tex).
- lean/NonnegativeOLS/Defs.lean and Main.lean: definitions and proofs.
- lean/palomar/NonnegativeOLS/: Challenge, Solution, comparator.json, formalization.yaml following the Fischer reference layout.
- lean/scripts/Audit.lean: axiom audit after successful compilation.

From `lean/`, run `lake exe cache get`, `lake build` and `lake env lean scripts/Audit.lean`. The Challenge contains eight intentional proof holes. The metadata validates against schema v0.4.
