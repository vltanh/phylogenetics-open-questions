# Nonnegative ordinary least squares on phylogenetic trees

**Catalogue:** cavallisforza1967.12 (1967, p. 564).
**Mathematical status: Claimed**, subject to independent review.
**Lean status: uncompiled draft of the algebraic core; graph-level formalization incomplete.**
**Palomar status: staged files, not validated or submitted.**

## Main result

For every finite pseudometric, a globally optimal nonnegative least-squares tree exists. Contract its zero internal edges. Every binary refinement with zero new edges is an unconstrained ordinary least-squares (OLS) optimum on its topology. Thus exhaustive search over ordinary OLS fits with negative fits rejected is exact for the globally nonnegative objective. Strict triangle inequalities force all optimal pendant lengths positive.

This answers the 1967 question for metric inputs; for general dissimilarities there is a three-taxon counterexample. Even on a strict Euclidean metric the globally signed optimum can beat the nonnegative optimum (sharp four-taxon gap 1/4).

## Literature audit

- Original question: Cavalli-Sforza and Edwards (1967), p. 564, https://doi.org/10.1111/j.1558-5646.1967.tb03411.x.
- Felsenstein (1997), constrained fixed-topology least squares, https://doi.org/10.1093/sysbio/46.1.101.
- Bryant and Waddell (1998), fast fixed-topology OLS, https://doi.org/10.1093/oxfordjournals.molbev.a025863.
- Hosseini et al. (2022), local NNI sign results and nonnegativity heuristics, https://doi.org/10.1002/net.22090. Their local results do not establish the global refinement theorem.
- Targeted catalogue, repository code and all-state PR searches for the exact ID and negative branch terminology returned no prior draft. Literature searches for global topology OLS nonnegative fits, rejection, and refinement did not locate the theorem. This is a search result, not a guarantee of novelty.

## Files and theorem correspondence

| Manuscript | Lean draft |
| --- | --- |
| Lemma 2 (residual blocks) | block_zero |
| Lemma 3 (one-sided variation and OLS) | one_sided, orthogonal_min |
| Theorem 1 (algebraic implication of local certificates) | refinement_ols |
| Theorem 1 (strict inequalities contradiction) | strict_obstruction |
| Proposition 4 (nonmetric obstruction) | triple_negative |
| Proposition 5 (sharp Euclidean gap) | quartet_gap, quartet_attained |

The paper derives the block assumptions from tree topology and global optimality. Lean explicitly assumes those algebraic hypotheses; it does not encode arbitrary trees, compact attainment, the derivation of the block hypotheses, the Euclidean embedding or the four-point theorem. The mathematical proof is complete as written; the graph-level formalization is not. No claim of Lean kernel verification, Comparator success or submission readiness is made. Source only; PDF not built.

## Reproduction

- docs/paper.tex: manuscript source (latexmk -pdf paper.tex).
- lean/NonnegativeOLS/Defs.lean and Main.lean: proof draft.
- lean/palomar/NonnegativeOLS/: Challenge, Solution, comparator.json, formalization.yaml following the Fischer reference layout.
- lean/scripts/Audit.lean: axiom audit after successful compilation.

From lean/, run lake exe cache get, lake build, then lake env lean scripts/Audit.lean. Comparator must be installed and configured before running lake env lake comparator --config=palomar/NonnegativeOLS/comparator.json. Challenge intentionally contains sorry stubs; the solution and core draft do not. Neither compilation nor metadata/schema validation has been performed.
