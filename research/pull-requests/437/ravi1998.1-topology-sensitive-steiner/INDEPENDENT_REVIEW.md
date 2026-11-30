# Independent agent review

**Reviewer:** OpenAI research agent `/root/projection_audit`, independent of the package's authoring agent.

**Date:** 2026-11-29 (America/Chicago).

**Status:** Mathematical and source review of an uncompiled draft; no human review or kernel verification is asserted.

## Scope and outcome

Reviewed the manuscript, `Defs.lean`, `FiniteLaw.lean`, `Support.lean`, `Main.lean`, `Edge.lean`, and the two Python checkers. The weighted bound is mathematically sound under its stated metric, exact-median, disjoint-leaf, and branching assumptions. No counterexample or missing probabilistic independence assumption was found. This is a partial topology-dependent guarantee, not a sharp performance characterization or a solution for a median budget smaller than the required branching.

The critical checks were:

- **Literal source candidates.** At a node, representatives come from disjoint child leaf sets, so the median is taken on exactly one occurrence from each child. Equal sequence values remain allowed. No occurrence is artificially repeated. The source's choices of a leaf median for one- and two-element subsets specialize the more general formal median assumption.
- **Order of random choices and ties.** All child outcomes, and therefore the selected median, are fixed before the representative passed upwards is chosen uniformly. The local estimate uses the exact median inequality after averaging only that final choice. Arbitrary fixed ties among exact medians do not affect it.
- **Boundary potential.** Expanding the conditional expectation gives coefficients `1 + a/d` on the median cost and `b/d` on the reference-to-representative cost. Median optimality and the triangle inequality therefore give precisely `q = 1 + (a+b)/d`. The child induction receives `(1,q)`, yielding the manuscript's edge recurrence with root coefficient one.
- **Original topology.** Placing the artificial root's reference label at an endpoint preserves the reference edge length. Removing its sampled label cannot increase cost, by the triangle inequality. Remaining internal labels stay in the same candidate set. Conversely, inserting an endpoint's candidate label preserves any candidate labeling's cost, so choice of rooting does not alter the candidate optimum.
- **Degree and depth consequences.** The fixed point `(d+1)/(d-1)` and finite-depth expression `(d+1-2*d^(-h))/(d-1)` satisfy the claimed recurrence. The update is increasing in the incoming coefficient and decreasing in a positive child count. The four reported irregular-tree coefficients agree with direct rational calculation.
- **Prior baseline.** Every leaf label occurs in the candidate set. The previously published lifted-tree bound `2(1-1/k)` therefore remains available without a second candidate optimization. It is correctly treated as external background.

## Primary sources checked

1. Ravi and Kececioglu, *Approximation algorithms for multiple sequence alignment under a fixed evolutionary tree*, Discrete Applied Mathematics 88 (1998), 355–366, [DOI](https://doi.org/10.1016/S0166-218X(98)00079-1). Read the authors' [full manuscript](https://www2.cs.arizona.edu/people/kece/Research/papers/RK98.ps), including Section 2's two-phase candidate algorithm, its regular-tree analysis, and Section 4's arbitrary-tree question. The manuscript explicitly formulates the Steiner subproblem on sequence multisets while enumerating subsets of leaf occurrences.
2. Wang, Jiang and Lawler, *Approximation Algorithms for Tree Alignment with a Given Phylogeny*, Algorithmica 16 (1996), 302–315, [author PDF](https://www.cs.cityu.edu.hk/~lwang/research/alg96.pdf), [DOI](https://doi.org/10.1007/BF01955679). Lemma 1 and Theorem 3 explicitly state `2(1-1/k)`. The argument allows arbitrary metric spaces; the paper notes the extension from its regular-tree presentation to bounded-degree trees.

This review did not independently repeat the entire repository and literature novelty search recorded elsewhere in the package. It does not certify publication priority.

## Formal-source and executable checks

The checked Mathlib source APIs include `div_le_div_of_nonneg_left`, `div_mul_cancel₀`, dependent `Fin.cons`, `Fin.sum_univ_two`, `Finset.univ_fin2`, and finite-sum inequalities. The review identified a redundant terminal simplification in `Law.expect_pi_sum`, requested an explicit constant-degree path equality theorem, and flagged the inherited package name in the Lake manifest. These were corrected. The reviewer subsequently source-checked the explicit `RootMinimumDegree`/`root_degree_range_ratio` statement and `pathCoefficient_replicate` equality theorem, and found no further issue. The inherited Lake manifest now names `SteinerTopology`.

An independent invocation of `python3 checks/verify.py` passed with seed `19980129`: 6,399 sampled labelings, 864 boundary-potential checks, 216 exact candidate optimizations, 189 finite-depth checks, 224 root-position invariance checks, and 7,908 candidate subsets. These finite checks support the implementation and proof design; they do not establish the unrestricted theorem.

No Lean compiler, elaborator, kernel replay, Comparator, NanoDa, or executed axiom audit was used in this review. In particular, source inspection cannot certify that every tactic elaborates. Submission interfaces and packaging added after this review remain the responsibility of the package's final audit.

*Signed: `/root/projection_audit`, independent AI review agent.*
