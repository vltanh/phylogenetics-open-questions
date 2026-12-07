# Standalone proof package

The standalone ZIP contains the pinned Lean project in the lean directory. Challenge and Solution use the same public definitions.

| Declaration in `SingletCodon` | Manuscript correspondence |
| --- | --- |
| `codon_generator_balance` | Section 2 detailed balance for the labelled triplet generator |
| `triangular_mass` | Normalization of finite parent-before-child conditional products |
| `joint_is_normalized` | Theorem 1 normalized law over ancestral and proposal assignments |
| `condition_on_supported_triplets` | Section 2 positive-mass support conditioning and observation projection |
| `gap_free_transmission` | Theorem 2 full transmission reduces to a transition on coherent triplets |
| `no_transmission` | Section 3 sums out proposals with zero matches |
| `frontier_step_exact` | Theorem 3 equality for the factor multiplication and elimination step |
| `active_variables_le` | Theorem 3 active variable count bound |
| `split_triplet_probability` | Section 4 joint and marginal probabilities in the synthetic deletion |
| `root_orientation_example` | Section 5 different long-row marginals under the two roots |
| `normalized_root_mixture` | Section 5 finite weighted average over orientations |

The formalization encodes matches by a map from child coordinates to supplying proposal coordinates and orders all triplet variables parent before child. The paper constructs that map from alignment columns and supplied phases. The formalization separates the local sum identity and cardinality bound from the end-to-end operation count proved in the manuscript. It uses supplied stochastic kernels throughout the tree factorization. Matrix exponentiation and independence of orientation in the reversibly aligned case are documented in the paper.

[Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json), [Comparator configuration](lean/palomar/SingletCodon/comparator.json), [Palomar metadata](lean/palomar/SingletCodon/formalization.yaml).
