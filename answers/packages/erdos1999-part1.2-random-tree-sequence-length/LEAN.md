# Lean proof map

Lean proves the finite majority estimates, conditional sign and path bounds, the implications of diameter limits and the Yule consistency equivalence under the stated height conditions. Algorithm correctness on accurate matrices, the generation of the random topologies, Brownian and branching walk estimates and the selection of a worst assignment belong to the manuscript. The formal experiment brackets success between the pathwise bound and the probability of finite correction on a reference tree.

## Model interfaces

[Defs](lean/RandomTreeDistance/Defs.lean) uses the original correction $-\log r/2$ for the finite topology experiment. [Weighted](lean/RandomTreeDistance/Weighted.lean) uses the doubled units $-\log r$ on compatible splits. Both have the same finite domain. The site mass in the latter is the actual edge-sign product law. [Law](lean/RandomTreeDistance/Law.lean) supplies finite expectations.

[Profile](lean/RandomTreeDistance/Profile.lean) allows the reference tree to be the actual tree or the topology with maximal permitted lengths. The experiment for an infimum is over topologies. For a single model law it can include all random lengths and the rooted history. The real indices of interest have $n\ge4$ and $k>0$. Smaller leaf counts use zero diameter. Model success must be measurable and lie between `accuracyFloor` and `allFiniteProbability` for positive site counts. The theorem `dominatedAccuracy` gives the comparison for trees with no longer paths. The manuscript supplies the implications from the accuracy event and the procedure's stopping rule to these bounds.

The uniform transfer takes the normalized diameter law at continuity points. For Yule trees, `yuleWindow` takes a high-probability bound on the diameter from below and on the exponential height sum from above. Its logarithmic gap is exactly the log of the ratio to the threshold. `windowConfidence` applies uniformly in the site count and bounds success away from one on bounded ratios.

## Local verification

Run `lake build` and `lake env lean scripts/Audit.lean` in `lean/`. The [Challenge](lean/palomar/RandomTreeDistance/Challenge.lean) contains statement placeholders for comparison. The [Solution](lean/palomar/RandomTreeDistance/Solution.lean) imports the library independently. The audit checks the library and Solution against the permitted axioms. The [configuration](lean/palomar/RandomTreeDistance/comparator.json) gives the targets for independent kernel replay.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `distance_defined_iff` | [Pair](lean/RandomTreeDistance/Pair.lean) | Section 1, finite correction |
| `likelihood_moments` | [Pair](lean/RandomTreeDistance/Pair.lean) | Theorem 1 and Corollary 2, majority and joint probability |
| `pair_probability_upper` | [Pair](lean/RandomTreeDistance/Pair.lean) | Theorem 1 and Corollary 2, majority and joint probability |
| `conditional_upper` | [Pair](lean/RandomTreeDistance/Pair.lean) | Theorem 1 and Corollary 2, majority and joint probability |
| `joint_probability_upper` | [Pair](lean/RandomTreeDistance/Pair.lean) | Theorem 1 and Corollary 2, majority and joint probability |
| `joint_sample_lower` | [Pair](lean/RandomTreeDistance/Pair.lean) | Theorem 1 and Corollary 2, majority and joint probability |
| `uniform_fixed_confidence` | [Rough](lean/RandomTreeDistance/Rough.lean) | Corollary 3 and Section 3, diameter quantiles |
| `uniform_consistency_iff` | [Rough](lean/RandomTreeDistance/Rough.lean) | Corollary 3 and Section 3, diameter quantiles |
| `yule_polynomial_bounds` | [Rough](lean/RandomTreeDistance/Rough.lean) | Corollary 3 and Section 3, diameter quantiles |
| `variable_rate_bounds` | [Rough](lean/RandomTreeDistance/Rough.lean) | Corollary 3 and Section 3, diameter quantiles |
| `spacedLeaves` | [Space](lean/RandomTreeDistance/Space.lean) | Lemma 4, spacing along the diameter |
| `site_law` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `pair_unit` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `pair_mean` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `pair_mult` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `dist_nonneg` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `dist_self` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `dist_le` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `diam_attained` | [Moments](lean/RandomTreeDistance/Moments.lean) | Section 4, split distances and sign laws |
| `simultaneousPositive` | [Tilt](lean/RandomTreeDistance/Tilt.lean) | Theorem 5, simultaneous positivity |
| `diameterObstruction` | [Reverse](lean/RandomTreeDistance/Reverse.lean) | Theorem 5, diameter obstruction |
| `signed_deviation` | [Deviation](lean/RandomTreeDistance/Deviation.lean) | Theorem 5, signed tail and logarithmic accuracy |
| `log_accuracy` | [Deviation](lean/RandomTreeDistance/Deviation.lean) | Theorem 5, signed tail and logarithmic accuracy |
| `pathAccuracy` | [Accuracy](lean/RandomTreeDistance/Accuracy.lean) | Theorem 5, matrix accuracy and reference paths |
| `dominatedAccuracy` | [Accuracy](lean/RandomTreeDistance/Accuracy.lean) | Theorem 5, matrix accuracy and reference paths |
| `diameterFloor` | [Accuracy](lean/RandomTreeDistance/Accuracy.lean) | Theorem 5, matrix accuracy and reference paths |
| `weightedAccuracy` | [Accuracy](lean/RandomTreeDistance/Accuracy.lean) | Theorem 5, matrix accuracy and reference paths |
| `finiteSaturation` | [Saturate](lean/RandomTreeDistance/Saturate.lean) | Theorem 5, complete correction and transfer bounds |
| `farDiameterSaturation` | [Saturate](lean/RandomTreeDistance/Saturate.lean) | Theorem 5, complete correction and transfer bounds |
| `treeBounds` | [Saturate](lean/RandomTreeDistance/Saturate.lean) | Section 4, reference-tree bounds for Corollary 6 |
| `weightedLimit` | [Sharp](lean/RandomTreeDistance/Sharp.lean) | Corollary 6, transfer through the model law |
| `uniformSharpCurve` | [Sharp](lean/RandomTreeDistance/Sharp.lean) | Theorem 7, uniform diameter law |
| `yuleSharpExponent` | [Sharp](lean/RandomTreeDistance/Sharp.lean) | Theorem 8, leading exponent |
| `windowFloor` | [Window](lean/RandomTreeDistance/Window.lean) | Theorem 8, finite conditional estimates |
| `windowRecovery` | [Window](lean/RandomTreeDistance/Window.lean) | Theorem 8, finite conditional estimates |
| `windowObstruction` | [Window](lean/RandomTreeDistance/Window.lean) | Theorem 8, finite conditional estimates |
| `windowConfidence` | [Critical](lean/RandomTreeDistance/Critical.lean) | Theorem 8, fixed confidence and consistency |
| `criticalConsistency` | [Critical](lean/RandomTreeDistance/Critical.lean) | Theorem 8, fixed confidence and consistency |
| `heightWindow` | [Main](lean/RandomTreeDistance/Main.lean) | Theorem 8, height criterion and logarithmic correction |
| `yuleWindow` | [Main](lean/RandomTreeDistance/Main.lean) | Theorem 8, height criterion and logarithmic correction |
