# Palomar standalone draft

Extract the accompanying ZIP and use the pinned project under `lean/`. The Challenge and Solution import the same definitions. All eight Solution proofs remain unfinished. The static interface audit compares the declarations with the Comparator configuration. Lean elaboration and Comparator were deferred.

| Draft declaration in `RepeatWeightChallenge` | Manuscript scope |
| --- | --- |
| `split_probabilities` | Theorem 1 finite-state matching and mismatching probabilities |
| `binary_weighted_vote` | Section 2 binary likelihood score for independent characters |
| `ascertainment_mass` | Section 2 equality of the two–two ascertainment normalizers |
| `symmetric_weight` | Theorem 2 symmetric hyperbolic expression |
| `symmetric_rate_comparison` | Theorem 2 strict monotonicity and limits |
| `stationary_threshold` | Theorem 3 sharp threshold and reverse interval |
| `skew_counterexample` | Section 3 rational likelihood ratios and reverse weight ordering |
| `binary_tv_optimal_rate` | Theorem 4 full-pattern total variation and optimum |

The finite model takes branch retentions as primitive probabilities. The analytic statements apply to the required exponential retentions. The paper explains how two adjacent repeat states give the binary interpretation and how equal prior probabilities for two topologies give success probability from total variation.

[Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json), [Comparator configuration](lean/palomar/RepeatWeight/comparator.json), [Palomar metadata](lean/palomar/RepeatWeight/formalization.yaml).
