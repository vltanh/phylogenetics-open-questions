# Verification and precise formal boundary

## Mathematical scope

The tree definition is a finite laminar hierarchy with all singleton clusters
and the full nonempty leaf set. A proper rooted triplet is displayed when
its three taxa are present and a cluster contains its pair but excludes its
outgroup. Restriction is literal cluster intersection with empty sets removed.

The sources prove the restriction tree and display lemmas, score domination,
exact compatible-witness scores and budget thresholds, a concrete suffix
caterpillar for arbitrary sorted triples, and a height-two common-outgroup
witness with exact taxon extraction. No target conclusion is a premise of its
own proof, and no custom axioms are present.

The NP/W[1] terminology, source hardness, standard tree/hierarchy
correspondence, BUILD, existing approximation algorithms and polynomial
encoding costs are explicitly external background or paper-level
consequences. The draft does not claim a formalized complexity theory or an
extracted executable.

## Checks

The independent tests compare displayed triplets by ancestor paths, enumerate tree restrictions and check hypergraph and graph budget optima. The package checker compares the challenge and solution with their source modules and verifies the archived bytes.

## Main statement mapping

| Paper | Source |
|---|---|
| Lemma 1 | `restriction_tree`, `restriction_display` |
| Theorem 2 | `score_le_mass`, `compatible_restriction_score`, `compatible_budget_threshold`, `compatible_optimizer` |
| Theorem 3 | `caterpillar_tree`, `hypergraph_realization`, `oriented_support`, `orientation_mass`, `support_unique` |
| Theorem 4 | `outgroup_tree`, `outgroup_compatible`, `outgroup_mass`, `absent_outgroup_zero`, `lift_unlift`, `unlift_card`, `outgroup_positive_threshold` |

The threshold theorem in Theorem 4 is stated for positive thresholds;
zero-score optima are handled in the manuscript by nonnegativity and the
existence of a feasible graph subset. Negative weights are excluded from
the optimization claims.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
