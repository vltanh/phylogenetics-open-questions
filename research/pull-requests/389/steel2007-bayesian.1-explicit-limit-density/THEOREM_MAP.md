# Exact paper and Lean scope

**Literature status:** the original density question is marked solved in Steel's author-maintained conjecture list (July 2018 edition, page 5, SC1; May 2010 update crediting Susko 2008): <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf>. This map describes a partial formalization of the package's independently derived formulas. It is not a claim of a new solution of the original question; novelty of the proposed inverse-Jacobian refinement is unconfirmed pending the full Susko article.

All Lean declarations below are under `StarDensity` in the library and under `StarDensityChallenge` in the independent Solution. The Challenge repeats the same definitions and selected theorem signatures. The implementation uses the kernel divided by a common `sqrt(2*pi)`, while the paper and Lean kernel definition use the unnormalized integral; normalized probabilities, inverse scores and the density are identical.

| Paper statement or proof step | Lean declaration(s) | Scope |
|---|---|---|
| Lemma 1: literal Gaussian integrability | `kernel_integrable` | Full displayed integrability statement |
| Lemma 1: differentiation under the half-line integral | `kernel_derivative_data`, `kernel_hasDerivAt` | Actual integral, proved with an integrable Gaussian derivative bound |
| Lemma 1: kernel and derivative strictly positive | `kernel_pos`, `kernelPrime_pos` | Actual integral support and Lebesgue measure |
| Lemma 1: strict monotonicity and continuity of H | `kernel_strictMono`, `kernel_continuous` | Full statements |
| Lemma 1: explicit negative and positive tail bounds | `kernel_negative_bound`, `kernel_positive_bound` | H(z) <= -1/z and H(z) >= exp(z-2) on their stated domains |
| Lemma 1: log-kernel onto and order isomorphism | `kernelLog_strictMono`, `kernelLog_surjective`, `kernel_log_iso_exists` | Actual kernel, not assumed inverse properties |
| Theorem 2: continuous strictly increasing scalar normalizer | `scalarSum_strictMono`, `scalarSum_continuous` | Any real order isomorphism |
| Theorem 2: endpoint signs, unique root and finite bracket | `scalarSum_lower`, `scalarSum_upper`, `scalar_root_existsUnique`, `scalar_root_bracket` | All real log-targets |
| Theorem 2: normalization and zero-sum recovery | `decoded_mass`, `decoded_normalization`, `decoded_plane` | Arbitrary positive weights and interior p |
| Theorem 2: injectivity on zero-sum plane | `equal_logodds_plane_unique` | Exact log-odds hypothesis |
| Theorem 2: concrete Gaussian inverse exists | `actual_kernel_inverse`, `actual_posterior_inverse_exists` | Literal H and weighted posterior map |
| Theorem 2: concrete Gaussian inverse unique | `actual_kernel_ratio_injective` | Equal actual H-ratios; posterior odds reduce to these for fixed positive weights |
| Theorem 3: four actual quotient derivatives | `prob1_partial_x`, `prob1_partial_y`, `prob2_partial_x`, `prob2_partial_y` | Actual HasDerivAt statements under the displayed scalar derivative hypotheses |
| Theorem 3: determinant and simplex formula | `jacobian_identity`, `jacobian_simplex`, `logOddsDet_identity` | Exact algebraic identity for those four derivatives |
| Theorem 3: strict positivity | `jacobian_positive`, `actual_kernel_jacobian_positive` | General positive values and literal weighted H |
| Theorem 3: actual weighted-kernel derivatives | `kernel_hasDerivAt_slope`, `weighted_kernel_hasDerivAt`, `kernelSlope_pos` | Instantiates the scalar derivative hypotheses |
| Gaussian exponent identity and center calculation | `gaussian_plane_identity`, `center_jacobian` | Algebraic parts only; normalization constants use ordinary Gaussian integration |
| Positive density expression | `density_positive` | Positivity of displayed denominator and numerator; not a probability-normalization theorem |
| Log-odds inverse matrix | `inverse_matrix_identity` | Two row identities (the other row follows by exchanging a and b) |

## Explicitly unmechanized mathematics

- The normal-CDF representation of H and the ODE H'=zH+1.
- Continuity of H', inverse-function-theorem assembly into a C1 diffeomorphism, and higher smoothness.
- The Gaussian probability law, its pushforward, the multivariate change-of-variables theorem and normalization of the final density.
- The source-model branch-coordinate identities, multinomial covariance and CLT, KL localization, Laplace approximation, and weak convergence in paper Section 3.
- The optional general boundary-power-kernel example.

These are proved or explained mathematically in the manuscript and independently checked where suitable, but there is no Lean theorem claiming that the complete stochastic limit has been mechanically verified. The formal targets are exactly their written analytic statements. No custom axioms substitute for the missing probability bridge.
