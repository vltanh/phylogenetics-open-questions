# Review and Lean coverage

[Manuscript](paper.pdf) · [Executable checks](../checks/verify.py) · [Lean proofs](../lean/HardPolytomy/Verified.lean)

## Source and statistical scope

Jaffe formulates the population loss by subtracting the distance squared to the origin inside the expectation. This permits a first metric moment. Section 4.2 proposes a testing interpretation of the estimated future unsticking probability, with a fully resolved population mean as the null and a specified codimension-one face as the alternative. The test in the manuscript concerns that BHV mean parameter. Its significance value controls the probability of rejection under the binary null. [Jaffe, Sections 4.1 and 4.2](https://arxiv.org/abs/2609.24816)

A geodesic uses only endpoint clades. At a codimension-one face, any resolving clade present in the observation is compatible with the whole endpoint union and gives a separate normal coordinate. This produces the signed folded score even for observations outside the adjacent pages. The tangent product also gives a linear tangential derivative. [Jaffe, Section 4.1](https://arxiv.org/abs/2609.24816) [Barden, Le and Owen, tangent geometry](https://doi.org/10.1007/s10463-016-0582-9)

The first-moment obstruction uses contamination along the chosen page to turn its drift positive and preserve the face coordinates in a neighborhood of the alternative. Strong convexity controls the mean displacement. A coupling controls the test probability on each finite prefix, which also rules out any finite-time rejection advantage under uniform anytime level. The bounded model retains the obstruction when a fold drift is zero, using contamination within the same support bound. [Bahadur and Savage](https://www.jstor.org/stable/2237199) [Lammers, Tran Van and Huckemann, Theorem 13](https://doi.org/10.1007/s10463-026-01008-4)

For bounded support, the empirical mean changes by at most twice the support radius divided by sample size after one replacement. The variance inequality and a replacement argument give the expected squared-error bound used with bounded differences. Under the binary null, localization leaves only the single-edge contractions of the true topology as possible rejections. Each has a fixed nonnegative-drift witness, so an anytime union bound covers the adaptive selector. The sample-size lower bound on the tripod concerns the fold margin. [Sturm, Sections 4 and 6](https://doi.org/10.1090/conm/338/06080) [Howard et al., Section 2](https://doi.org/10.1214/18-PS321)

Tests 5.1 and 5.3 of Lammers, Nye and Huckemann test for split presence, and Test 5.7 compares distributions on a common sticky stratum. The alternative here is an exact codimension-one face of the population mean. [Lammers, Nye and Huckemann, Sections 5.1 and 5.2](https://arxiv.org/abs/2407.03977)

## Formal and executable coverage

| Verified fact | Lean declarations |
| --- | --- |
| Face retention and the count of single-edge contractions | `chart_retention_certificate`, `contraction_card` |
| Contamination arithmetic, displacement bound and finite-prefix bound | `directional_contamination`, `contaminated_mean_distance`, `contamination_prefix_bound`, `null_closure_bounds_test_power` |
| Adaptive witness-event inclusion and its probability bound | `adaptive_witness_inclusion`, `level_from_finitely_many_witnesses` |
| Fold range, positive null witness, mixture weights, and power and lower-bound arithmetic | `normal_fold_absolute_bound`, `minimizer_fold_positive`, `mixture_weight_partial_sum`, `dyadic_power_exponent`, `tripod_binary_kl_bound` |

The Lean statements give the geometry and probability calculations conditional on their abstract hypotheses. The manuscript supplies the BHV geometry, measure-law coupling, empirical barycenter concentration and supermartingale validity. The finite checker enumerates contraction incidences, checks significance inversion, propagates exact rational null path masses, and tests the contamination and fold-margin formulas.

The prototype compares each observed tree's squared radius and accumulates fold sums in exact rational arithmetic. It uses floating point for the log significance formula. The bounded theorem takes a population support bound known independently of the observations, and the solver certificate bounds the distance from the supplied tree to the empirical mean. The checks include finite radii near both ends of the floating-point range.

## Reproducibility

The frozen [PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/144d4cb56defab45e2adb773e2735fced9ab57a0/answers/packages/jaffe2026.4-hard-polytomy-test) passes its Python fixtures and archive hash. Its Lean build elaborates statements with proof holes. The pinned Lean package builds with warnings treated as errors and the axiom audit allows `propext`, `Classical.choice`, and `Quot.sound`.

The standalone package contains Challenge statements and a proved Solution importing the verified module. The archive preserves the reviewed proof scope in its Comparator configuration and Palomar metadata.
