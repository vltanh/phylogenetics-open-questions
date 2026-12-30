# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/QuartetKmer/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `QuartetKmerChallenge` statements in [Challenge](../lean/palomar/QuartetKmer/Challenge.lean) and [Solution](../lean/palomar/QuartetKmer/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Distance transformation (`lem:distance`) | [Boundary](../lean/QuartetKmer/Boundary.lean) | `source_formula`, `expected_distance_eq_iff` |
| Distance transformation (`lem:distance`) | [AllKMain](../lean/QuartetKmer/AllKMain.lean) | `mer_normalized_distance_eq_iff` |
| Realization in the source model (`lem:source`) | [Dimension](../lean/QuartetKmer/Dimension.lean) | `source_realization` |
| Opposite path products (`lem:paths`) | [Boundary](../lean/QuartetKmer/Boundary.lean) | `path_products_positive`, `opposite_path_products` |
| Separation at a known population and for single letters (`prop:known`) | [Boundary](../lean/QuartetKmer/Boundary.lean) | `merSignal_strictMono`, `fixed_population_distinct`, `one_mer_distinct` |
| Inward inverse directions (`lem:inverse`) | [LocalOverlap](../lean/QuartetKmer/LocalOverlap.lean) | `overlap_two_constraints`, `exists_open_overlap_of_inward_direction` |
| Ambiguity in parameter space (`lem:parameters`) | [LocalOverlap](../lean/QuartetKmer/LocalOverlap.lean) | `exists_open_source_ambiguity` |
| Population derivative (`lem:tangent`) | [AllKExpansion](../lean/QuartetKmer/AllKExpansion.lean) | `slopeX_pos`, `population_tangent`, `population_tangent_pos` |
| Population derivative (`lem:tangent`) | [Results](../lean/QuartetKmer/Results.lean) | `population_ratio_derivative` |
| Ordering at small fidelities (`lem:scales`) | [Results](../lean/QuartetKmer/Results.lean) | `small_fidelity_ordering` |
| Ordering at small fidelities (`lem:scales`) | [AllKMain](../lean/QuartetKmer/AllKMain.lean) | `exists_positive_population_quotients` |
| Derivative factorization (`lem:derivatives`) | [AllKMain](../lean/QuartetKmer/AllKMain.lean) | `mer_star_same_image` |
| Derivative factorization (`lem:derivatives`) | [AllKDerivatives](../lean/QuartetKmer/AllKDerivatives.lean) | `merChart12_hasStrictFDerivAt`, `merChart14_hasStrictFDerivAt` |
| Derivative factorization (`lem:derivatives`) | [AllKExpansion](../lean/QuartetKmer/AllKExpansion.lean) | `unit_jacobians` |
| Contrast equations (`lem:quotient`) | [AllKGeometry](../lean/QuartetKmer/AllKGeometry.lean) | `quotient12`, `quotient14` |
| Contrast equations (`lem:quotient`) | [Results](../lean/QuartetKmer/Results.lean) | `quotient_injectivity`, `quotient_inward_coordinate` |
| Opposite population velocities (`lem:inward`) | [AllKGeometry](../lean/QuartetKmer/AllKGeometry.lean) | `merJacobian12_injective`, `merJacobian14_injective`, `opposite_population_velocities` |
| Overlap across a population cut (`thm:band`) | [AllKMain](../lean/QuartetKmer/AllKMain.lean) | `band_overlap` |
| Ambiguous parameter sets (`cor:signals`) | [AllKMain](../lean/QuartetKmer/AllKMain.lean) | `all_k_open_overlap`, `all_k_open_parameter_ambiguity` |
| Ambiguous parameter sets (`cor:signals`) | [Boundary](../lean/QuartetKmer/Boundary.lean) | `band_parameter_ambiguity` |
| Expected distances for a single word length (`thm:distance`) | [AllKMain](../lean/QuartetKmer/AllKMain.lean) | `all_k_distance_open_overlap`, `all_k_distance_collision` |
| Expected distances for a single word length (`thm:distance`) | [Boundary](../lean/QuartetKmer/Boundary.lean) | `band_expected_distance_overlap`, `overlap_iff` |
| Failure of generic quartet identification (`thm:dimension`) | [Dimension](../lean/QuartetKmer/Dimension.lean) | `source_open_overlap`, `dimension_of_open_subset`, `definition_4_1_fails` |
| Rational star certificate (`lem:certificate`) | [Results](../lean/QuartetKmer/Results.lean) | `two_mer_charts`, `rational_derivatives`, `nonsingular_certificate`, `inward_certificate` |
| Rational star certificate (`lem:certificate`) | [Certificates](../lean/QuartetKmer/Certificates.lean) | `star_same_image` |
| Two-mer overlap from the certificate (`prop:example`) | [Main](../lean/QuartetKmer/Main.lean) | `two_mer_open_overlap`, `two_mer_open_parameter_ambiguity`, `normalized_distance_eq_iff`, `two_mer_distance_collision` |

## Observation and assumptions

[Defs](../lean/QuartetKmer/Defs.lean) uses vectors indexed in the order 12, 13, 14, 23, 24, 34. A point of `sourceDomain` has edge fidelities in (0,1] and positive scaled population θ. A point of `positiveDomain` uses the internal defect h instead of its fidelity 1−h, population coordinate s = 8θ/3 and strict inequalities on the edges. The definition `sourceDistances` includes the constant summand and sequence-length factor in the published expectation. The path-product vectors implement splits 12|34 and 14|23.

The model maps extend to signed h near a star. The strict derivatives and inverse maps apply at h = 0. The sets `narrowDomain c δ η false` and `narrowDomain c δ η true` impose h > 0 and restrict populations to the lower and upper sides of c respectively. The bound η controls the pendant fidelities and h. The theorem on known population compares points of the strict domain. An unresolved star need not determine a split.

The identity coordinate projection witnesses dimension six for both source images and their intersection. The proof uses the cardinality bound on injections into the coordinate set for the converse inequality. Standard facts about semialgebraic sets, taxon relabelling and the interpretation of branch lengths by logarithms appear in the manuscript. The stochastic derivation of the expectation is external. [Model provenance](REPORT.md) records the source conventions.

For the two-mer example the inverse products in Lean certify nonsingularity. [Exact symbolic checks](../checks/VERIFICATION.md) compute the determinant values in the paper and verify the matrices by differentiating the model directly.
