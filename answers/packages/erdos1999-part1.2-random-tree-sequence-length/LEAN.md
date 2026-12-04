# Lean draft

[Defs.lean](lean/RandomTreeDistance/Defs.lean) encodes strict majority and the original one-pair finite experiment. [Weighted.lean](lean/RandomTreeDistance/Weighted.lean) encodes finite weighted binary trees as compatible split systems, independent edge signs at each site and the all-pairs finite-correction event. The weighted experiment permits continuous edge-length laws.

| Manuscript | Lean declarations |
| --- | --- |
| §1, saturation criterion | distance_defined_iff |
| Theorem 1, likelihood moments and probability bound | likelihood_moments, pair_probability_upper, conditional_upper |
| Corollary 2, random topology bounds | joint_probability_upper, joint_sample_lower |
| Corollary 3 | uniform_fixed_confidence, uniform_consistency_iff, yule_polynomial_bounds |
| §3, variable mutation regime | variable_rate_bounds |
| Lemma 4, selected leaves | spacedLeaves |
| Theorem 5, lower and upper conditional thresholds | farDiameterSaturation, weightedAccuracy |
| Corollary 6, transfer to random model trees | weightedLimit |
| Theorems 7–8, uniform-law and Yule–Harding limits | uniformSharpCurve, yuleSharpExponent |

Fourteen library proofs have explicit placeholders. The other two declarations retain their draft tactic scripts. The algorithm steps, conditioned contour limit, weighted branching-random-walk speed, and worst-assignment corollaries are proved or cited in the manuscript. The Lean statements for the two specific topology laws take the relevant diameter limits as hypotheses. The Challenge and Solution track the same declarations. The toolchain, Mathlib commit and transitive revisions are pinned. Elaborating Lean, running the Comparator and auditing kernel axioms were deferred.
