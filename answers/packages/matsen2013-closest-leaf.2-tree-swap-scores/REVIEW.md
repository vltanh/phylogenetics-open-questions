# Score identities and separator hypotheses

All declarations below are in namespace `TreeSwap`. The independent Challenge
and Solution restate them in `TreeSwapChallenge` with identical signatures.

| Numbered paper result | Lean declaration(s) | Hypotheses and scope |
|---|---|---|
| Theorem 1 | `nearest_pair_exists`, `nearest_pair_cost`, `nearest_after_swap`, `singleton_change` | Finite facility set, arbitrary real dissimilarities, at least two facilities for existence, an actual nearest-pair witness for pair identities, singleton handled separately |
| Lemma 2 | `min_hinge` | Arbitrary two real numbers |
| Theorem 3 | `swap_delta_formula` | Actual nearest-pair witnesses for every demand, arbitrary real weights and dissimilarities |
| Lemma 4 | `split_distance_routes` | Distance defined by a finite sum of weighted Boolean cuts, the middle point satisfies `CutBetween` |
| Theorem 5 | `separator_cones` | Explicit `SeparatorCertificate`, arbitrary real weights and radii, the same cut distance |
| Lemma 6 | `threshold_moments` | Finite indexed family, signed real weights and real thresholds |
| Corollary 7 | `certified_swap_scores` | Actual nearest pairs plus the structural separator certificate |
| Lemma 8 | `incidence_budget` | A supplied pointwise cardinality bound on finite ancestor sets |

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves nearest-pair existence and the actual cost identity for arbitrary real dissimilarities and demand weights. The routed version uses a finite Boolean cut distance and an explicit separator certificate. The singleton theorem is separate. Constructing the certificate for a tree, finding the nearest pairs efficiently and counting machine operations are paper arguments. This accelerates evaluation of a fixed selection’s exchanges. Global optimality and machine runtime are separate questions.

## Argument

Removing the designated nearest label exposes its distinct runner-up even at ties. The hinge expansion separates the global insertion contribution from the owner correction. For each pair, only one ancestor survives the whole-minus-child subtraction. Its hub lies between the two endpoints on every cut, so the split distance adds. The threshold-moment identity supports signed weights, and the incidence bound sums the supplied ancestor bounds.

The [Python checker](checks/verify.py) compares exact costs with independent shortest-path distances. It checks the surviving ancestor using the actual edge cuts. Singleton scores use rerooted distance sums, with the facility and candidate lists formed in vertex order.
