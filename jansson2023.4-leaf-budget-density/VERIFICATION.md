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

## Completed checks

- `checks/verify.py`: 20 hypergraphs, 258 subset optima, 5,404 graph/budget
  comparisons, 150 rationally weighted instances, 818 restriction comparisons.
- Independent literal ancestor paths test displayed triplets. The binary-tree
  enumeration gives the known sequence 1, 1, 3, 15, 105, 945 through six taxa.
- Challenge definitions and statements and the standalone Solution are
  generated from the canonical source modules. The check refuses drift.
- The source scan rejects admissions, custom axioms, unsafe and native
  decision tactics in proof-library/Solution files.

- All five manuscript pages were rendered and visually inspected: equations,
  theorem breaks, the alignment table and references are readable and unclipped.
- Metadata validates against the vendored official v0.4 schema. The dispatcher
  and version schema were retrieved from `mathlib-initiative/formalization.yaml`
  (blob SHAs `3c82c7f4580685888ce1719bfc394530c98ebb49` and
  `19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996`, respectively).
- The primary agent reviewed all four canonical source modules against the
  manuscript, including support containment, zero-score cases, nonnegative
  weights, and the inverse outgroup extraction. Pinned Mathlib declarations
  were inspected where APIs required confirmation.
- A separate consensus-research agent reviewed the manuscript and all four
  source modules. It found no mathematical or source-level blocker, confirmed
  the restriction/caterpillar/outgroup reductions, and checked that positive
  thresholds and isolated vertices are handled explicitly. This was source
  review, not compilation or independent human peer review.
- The deterministic bundle is rebuilt from source bytes; `checks/package.py
  --check` validates metadata, target synchronization and every archived byte.

## Not executed

Lean elaboration, kernel replay, dependency/axiom inspection, Comparator,
NanoDa, and external Palomar submission. The user waived compilation.
The standard-axiom list in the configuration is the allowed list, not a
measured dependency report.

## Main statement mapping

| Paper | Source |
| --- | --- |
| Lemma 1 | `restriction_tree`, `restriction_display` |
| Theorem 2 | `score_le_mass`, `compatible_restriction_score`, `compatible_budget_threshold`, `compatible_optimizer` |
| Theorem 3 | `caterpillar_tree`, `hypergraph_realization`, `oriented_support`, `orientation_mass`, `support_unique` |
| Theorem 4 | `outgroup_tree`, `outgroup_compatible`, `outgroup_mass`, `absent_outgroup_zero`, `lift_unlift`, `unlift_card`, `outgroup_positive_threshold` |

The threshold theorem in Theorem 4 is stated for positive thresholds;
zero-score optima are handled in the manuscript by nonnegativity and the
existence of a feasible graph subset. Negative weights are excluded from
the optimization claims.
