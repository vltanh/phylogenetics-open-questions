# Formal scope

Lean proves the formulas from uniform leaf growth and the PDA split kernel, the equivalence of the oriented PDA law to uniform plane trees, the finite crossover and strict increase. It checks the series and growth identities over the rationals.

The index is base-two entropy given by the fork recurrence. Lean indexes trees by internal vertices, one less than the leaf count. The labelled counting interpretation of the PDA kernel, the relation to leaf depths and the operation cost argument are provided in the paper.

[Paper](paper.pdf) · [Challenge](../lean/palomar/B2Variance/Challenge.lean) · [Solution](../lean/palomar/B2Variance/Solution.lean) · [Comparator](../lean/palomar/B2Variance/comparator.json)

The table lists the library declarations. The corresponding Challenge targets have the same short names in the namespace `B2VarianceChallenge`.

| Paper | Lean source | Theorem |
| --- | --- | --- |
| Lemma 4. one-step tree moment identities | [Yule](../lean/B2Variance/Yule.lean) | `growth_moments` |
| Theorem 1. Yule mean | [Yule](../lean/B2Variance/Yule.lean) | `yule_mean` |
| Theorem 1 proof. collision moment | [Yule](../lean/B2Variance/Yule.lean) | `yule_collision` |
| Theorem 1. Yule closed variance | [Yule](../lean/B2Variance/Yule.lean) | `yule_variance` |
| Lemma 5. duplicate-free enumeration | [Shapes](../lean/B2Variance/Shapes.lean) | `shapes_nodup` |
| Lemma 5. plane root law | [Shapes](../lean/B2Variance/Shapes.lean) | `uniform_root_split` |
| Section 3 source bridge. exact PDA split kernel | [PDABridge](../lean/B2Variance/PDABridge.lean) | `pdaSplit_catalan` |
| Section 3 source bridge. equality of finite laws | [PDABridge](../lean/B2Variance/PDABridge.lean) | `pda_eq_uniform` |
| Proposition 6. second-moment series | [UniformSeries](../lean/B2Variance/UniformSeries.lean) | `square_series_closed` |
| Proposition 6. nonrecursive Catalan sum | [Uniform](../lean/B2Variance/Uniform.lean) | `dRec_eq_closed` |
| Theorem 2. PDA mean | [PDABridge](../lean/B2Variance/PDABridge.lean) | `pda_mean` |
| Theorem 2. PDA finite variance | [PDABridge](../lean/B2Variance/PDABridge.lean) | `pda_variance` |
| Corollary 3. constant-storage PDA recurrence | [PDABridge](../lean/B2Variance/PDABridge.lean) | `pda_variance_step` |
| Section 3 source bridge. unordered invariance | [PDABridge](../lean/B2Variance/PDABridge.lean) | `entropy_iso` |
| Theorem 7, central binomial bound | [Comparison](../lean/B2Variance/Comparison.lean) | `central_lower` |
| Theorem 7, harmonic bound | [Comparison](../lean/B2Variance/Comparison.lean) | `harmonic2_lower` |
| Theorem 7, Yule upper bound | [Comparison](../lean/B2Variance/Comparison.lean) | `yule_envelope` |
| Theorem 7, ordering from six leaves | [Comparison](../lean/B2Variance/Comparison.lean) | `pda_exceeds_yule` |
| Theorem 7, all finite comparisons | [Comparison](../lean/B2Variance/Comparison.lean) | `variance_crossing` |
| Theorem 7, strict Yule growth | [Comparison](../lean/B2Variance/Comparison.lean) | `yule_strict` |
| Theorem 7, strict PDA growth | [Comparison](../lean/B2Variance/Comparison.lean) | `pda_strict` |
