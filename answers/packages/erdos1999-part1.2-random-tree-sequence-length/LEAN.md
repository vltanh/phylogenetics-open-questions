# Lean scope

`lean/RandomTreeDistance/Defs.lean` encodes the conditional law at a diameter pair as a finite product of signs. The guarded correction returns `none` on a nonpositive empirical correlation. The experiment stores a finite probability distribution over topologies for each leaf count, with a site-conditional success probability. The requirement of a finite distance and the CFN diameter-pair correlation bound are explicit. The published sufficient bound and the random-tree diameter statements are hypotheses, so the draft can be used with either algorithm without representing its internal implementation.

| Manuscript | Lean declarations |
| --- | --- |
| §1, saturation criterion | `distance_defined_iff` |
| Theorem 1, likelihood moments and probability bound | `likelihood_moments`, `pair_probability_upper`, `conditional_upper` |
| Corollary 2, random topology bounds | `joint_probability_upper`, `joint_sample_lower` |
| Corollary 3 | `uniform_fixed_confidence`, `uniform_consistency_iff`, `yule_polynomial_bounds` |
| §3, variable mutation regime | `variable_rate_bounds` |

The draft has eight unfinished proofs. They are the finite likelihood moments, the Cauchy–Schwarz event inequality, the two averaged bounds, and the four asymptotic statements. The other two declarations have tactic scripts awaiting elaboration. Challenge contains the expected comparator placeholders, and Solution imports and applies the draft declarations. Lean compilation, the Palomar comparator, and the axiom audit are deferred. `lean-toolchain` and `lake-manifest.json` pin the toolchain and dependencies.
