# The source and the Lean draft

Cavender defines the observable count by excluding patterns 0 and 15. Equation (3) uses the greatest integer at most the ratio of the observed count to three times the coin probability. Equation (4) is the lower binomial CDF through the integer threshold. Equation (5) displays an infimum over all integers strictly larger than the observed count. Equation (7) is its limiting Poisson CDF. We checked the equations in the scanned printed pages, including the floor and strict inequality. When all patterns are observable the paper uses a separate fixed-known-total calculation in (6). [Original source](https://doi.org/10.1016/0025-5564(81)90087-0)

The catalogue row for `cavender1981.2` provides no result, linked works or draft. An earlier repository screen in `susko2004.4-rate-curvature` parked the problem because the equations could not be recovered. The adjacent draft `cavender1981.4-filtered-parsimony-calibration` studies character-specific probabilities and a different conditioning experiment. An all-state PR search for this question ID yielded no duplicate before publication.

Anderson and Samuels establish fixed-mean binomial CDF monotonicity on both sides of the mean, with a trial-number condition for the intermediate integer. The one-third lattice in this problem ensures their condition always holds in the required domain. This is the basis of the Literature label. We treat Cavender's clipped floor cell separately and derive the fixed-threshold convergence coefficients. We found no prior phylogenetic paper making the displayed-versus-floor endpoint correction. Pinelis is a later related comparison source. [Anderson and Samuels (1967)](https://digicoll.lib.berkeley.edu/record/112999/files/math_s5_v1_article-01.pdf) · [Pinelis (2020)](https://arxiv.org/abs/2008.01125)

| Result | Lean targets |
| --- | --- |
| Theorem 1, threshold and both exact levels | `lattice_gap`, `one_coin_identity`, `general_derivative`, `fixed_derivative`, `derivative_sign`, `interpolation_endpoints`, `cdf_at_or_after`, `adjacent_order`, `poisson_limit`, `tail_exact`, `full_after_observed`, `floor_dominance`, `floor_lower_equiv`, `floor_nonattainment`, `exact_confidences`, `poisson_iff` |
| Theorem 2, clipped floor cell | `cap_coefficients`, `cap_slope`, `capped_cell` |
| Theorem 3, signed leading coefficient and boundary rate | `rate_bounds` |

The Challenge defines both confidence-level domains directly. In the floor model the continuous variable is the equilibrium coin probability, which covers the whole interval `(0,1/4]`. The GLB statements record finite attainment below the mean and strict nonattainment in the Poisson case. The formal targets concern positive observed count and a nonnegative integer threshold.

Seven direct implementation holes remain in `general_derivative`, `fixed_derivative`, `interpolation_endpoints`, `poisson_limit`, `capped_cell`, `floor_dominance` and `rate_bounds`. Other declarations have draft scripts, some using these results. No Lean build, axiom audit or kernel comparison was run. The manuscript supplies full proofs. Static package checks, exact rational calculations and manuscript rendering passed.
