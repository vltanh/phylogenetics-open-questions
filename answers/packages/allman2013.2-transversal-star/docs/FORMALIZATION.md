# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/TransversalSTAR/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `TransversalSTARChallenge` statements in [Challenge](../lean/palomar/TransversalSTAR/Challenge.lean) and [Solution](../lean/palomar/TransversalSTAR/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Surviving ancestors (`lem:path`) | [Pruning](../lean/TransversalSTAR/Pruning.lean) | `depth_after_literal_pruning` |
| Surviving ancestors (`lem:path`) | [Projection](../lean/TransversalSTAR/Projection.lean) | `prunedDepth_eq_eventDepth` |
| Exact occupancy formula (`thm:formula`) | [Projection](../lean/TransversalSTAR/Projection.lean) | `oriented_mean`, `projection_formula`, `star_literal_average`, `star_formula`, `uniformChoice_normalized`, `uniformChoice_region` |
| Distance range (`lem:range`) | [Range](../lean/TransversalSTAR/Range.lean) | `pruned_range`, `star_range` |
| Excluding a pair from a product (`lem:skip`) | [Range](../lean/TransversalSTAR/Range.lean) | `skip_pair_eq`, `fast_avoid` |
| Law and expected distances (`thm:law`) | [Finite](../lean/TransversalSTAR/Finite.lean) | `pushforward_expectation`, `mean_from_common_restriction_law`, `weighted_common_mean` |
| Law and expected distances (`thm:law`) | [Sampling](../lean/TransversalSTAR/Sampling.lean) | `fixed_restrictions`, `star_mean` |
| Law and expected distances (`thm:law`) | [Weights](../lean/TransversalSTAR/Weights.lean) | `weight_mean` |
| Finite-sample output law (`thm:outputs`) | [Sampling](../lean/TransversalSTAR/Sampling.lean) | `product_restrictions`, `output_law` |
| Conditional risk (`thm:risk`) | [Finite](../lean/TransversalSTAR/Finite.lean) | `risk_decomposition`, `risk_domination`, `contrast_domination` |
| Conditional risk (`thm:risk`) | [Weights](../lean/TransversalSTAR/Weights.lean) | `risk_strict_iff` |
| Variance savings (`lem:saving`) | [Weights](../lean/TransversalSTAR/Weights.lean) | `variance_saving` |
| Risk of a weighted estimate (`lem:weights`) | [Weights](../lean/TransversalSTAR/Weights.lean) | `weight_risk`, `equal_normalized`, `weight_squares`, `weight_identity` |
| Equal weighting and the cost of downweighting (`thm:minimax`) | [Weights](../lean/TransversalSTAR/Weights.lean) | `robust_risk`, `no_downweight` |
| Equal weighting and the cost of downweighting (`thm:minimax`) | [Selection](../lean/TransversalSTAR/Selection.lean) | `robust_among_designs` |
| Contrast-specific optimal share (`cor:oracle`) | [Weights](../lean/TransversalSTAR/Weights.lean) | `oracle_weights` |
| Contrast-specific optimal share (`cor:oracle`) | [Selection](../lean/TransversalSTAR/Selection.lean) | `optimal_share` |
| Entrywise margin (`lem:margin`) | [Finite](../lean/TransversalSTAR/Finite.lean) | `triple_margin` |
| One-sided comparison errors (`thm:tail`) | [Selection](../lean/TransversalSTAR/Selection.lean) | `contrast_error`, `triple_error_bound` |
| A single genealogy (`thm:scalar`) | [Counterexample](../lean/TransversalSTAR/Counterexample.lean) | `witness_valid`, `witness_pruning_false`, `witness_pruning_true`, `witness_values`, `scalar_reweighting_impossible` |
| Ancestral and branch states (`lem:states`) | [Coalescent](../lean/TransversalSTAR/Coalescent.lean) | `root_first_merger`, `lineage_masses` |
| An obstruction in expectation (`thm:population`) | [Coalescent](../lean/TransversalSTAR/Coalescent.lean) | `single_pair_contrasts`, `duplicated_pair_contrast`, `mean_scalar_obstruction` |
| Arbitrary excess sampling (`thm:many`) | [Multiplicity](../lean/TransversalSTAR/Multiplicity.lean) | `merger_bounds`, `time_factor`, `positive_depth_gap`, `mismatch_from_depth_gap` |

## Interpretation of the statements

[Defs](../lean/TransversalSTAR/Defs.lean) defines the labelled binary tree, literal restriction, optional depth, product choices, occupancy formula, probability sums and scalar examples. The algebraic projection identity requires normalized rows and distinct species indices. For the distance bounds, every choice with nonzero weight must pick distinct endpoints present on the tree. Sampling from disjoint, nonempty species groups gives this property.

In `star_mean`, the fixed-choice law is a distribution on a finite set of restricted outcomes. The statistic on each supported restriction is the distance in the actual pruned tree. Sampling consistency supplies the law in the multispecies coalescent. The product result `output_law` applies to statistics of the entire list. Locus-specific finite sets can be embedded in common sets with zero weights on unused outcomes.

In `weight_risk` and `triple_error_bound`, the finite space is the joint experiment, and across-locus centered cross-products have zero expectation. A fixed contrast has ordinary variance V and locus savings R. The minimax criterion is a uniform risk ceiling V/N, attained for zero savings and approached by simultaneous small savings. `robust_among_designs` handles this latter case. The argument that increasing terminal durations gives small savings belongs to the coalescent application. The oracle formula assumes the variance saving is known.

For the symmetric quartet, `rootMoments` gives the expected attachment depth and pair depth through the first-merger recursion. `ordinaryMean` and `extraMean` average the conditional depths over entering lineage counts. `fullDistance` conditions on survival of the duplicated sample. The arbitrary-multiplicity theorem uses the exponential-moment product, the conditional depth lower bound and the contradiction to affine calibration. In `positive_depth_gap` the index covers states with multiple surviving lineages from species A. The number entering the AB branch is k + 3 including B. States with a single surviving A lineage contribute zero to the contrast.

[Model provenance](REPORT.md) separates these finite calculations from the continuous-time interpretation and published results. [Independent checks](../checks/VERIFICATION.md) evaluate complete labelled histories and exercise the executable.
