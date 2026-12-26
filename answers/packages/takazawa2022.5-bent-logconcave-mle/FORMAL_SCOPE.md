# Bent log-concavity on a star

The finite union is over fixed ray supports with a common finite origin. Global comparison assumes attained component fits. The likelihood classification uses unit observations on distinct arms with strictly positive weights. The interval profiles allow nonnegative residual mass, and equality forces the chord profiles and zero residual mass. The paper interprets these profiles as densities on the star.

The hypotheses of `StarBent` and `StarScaled` use actual secants on the supported intervals. The latter scales the distinguished ray by the bend factor. The code compares component optimizers through `optimal_over_star_union`.

`TwoArmProfile` has a common origin, continuous concave logs on unit arms, the observed endpoint heights and the bend constraint at each positive pair of radii. `branchMass` is an interval integral of the two exponential chords. The normalized envelope is realized on three rays via `sourceLogs` and `sourceRadii`. The unused ray has zero density off the origin.

## Numbered results

Canonical namespace `BentLikelihood`. Palomar namespace `BentLikelihoodChallenge`.

| Paper result | Principal canonical declarations |
|---|---|
| Lemma 2.1, source secant equivalence and sign orientation | `secant_bound_iff`, `no_two_positive`, `oriented_pair` |
| Theorem 2.2, finite union, convex components | `bent_iff_union_scaled`, `star_exact_union`, `star_scaled_convex`, `glue_first_piece` |
| Corollary 2.3, exact finite reduction | `optimal_over_star_union` |
| Proposition 2.4, failure of convexity | `pair_midpoint_counterexample`, `affine_star_iff`, `affine_star_nonconvex` |
| Proposition 3.1, minimal center and tent envelopes | `profile_center_lower`, `profile_envelope_lower`, `envelopeProfile` |
| Theorem 3.2, global bound, attainment, equality and optimizer equivalence | `profile_mass_lower`, `profile_likelihood_bound`, `profile_equality`, `feasible_envelope`, `feasible_bound`, `likelihood_optimal_iff` |
| Lemma 4.1, normalizer analysis | `mass_continuous`, `mass_pos`, `mass_strictConvex`, `mass_linear_lower`, `mass_quadratic_upper`, `mass_coercive_lower`, `branch_min_exists_unique` |
| Proposition 4.2, exact orientation phase transition | `explicit_improvement`, `branch_zero_min_iff`, `branch_positive_min` |
| Theorem 4.3, all weighted two-point optima | `orientation_strict`, `equal_weight_minimizers`, `heavier_endpoint_unique`, `ordinary_equal_weights_unique`, `equal_weight_complete`, `signed_mass_swap` |
| Corollary 4.4, original parameter two global MLEs | `source_nonunique`, `positive_arm_densities_differ` |
| Actual source-star realization in Section 3 | `source_logs_bent`, `source_density_common_origin`, `source_density_zero_unused`, `source_density_zero_tail`, `source_density_interval_mass`, `source_density_normalized` |

For negative imbalance `feasible_swap` and `signed_mass_swap` exchange the arms. Equality of profiles on each supported interval is pointwise by continuity. Reflected maximizers differ at all positive radii on the two supported arms.

The manuscript explains scaling a common radius to one, interpreting supported intervals as a metric star and passing to densities up to equality almost everywhere. General-sample existence, almost-sure uniqueness, higher-dimensional bending and formal verification of the numerical code remain outside the scope.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
