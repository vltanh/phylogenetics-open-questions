# Manuscript and Lean correspondence

Lean covers the finite categorical likelihood bound, the numerical probability limit, spectral uniqueness, quartet perturbation, contrast separation, the score comparison and the finite change of measure. The determinant argument, mask process and almost-sure results are manuscript proofs.

| Paper | Lean statement(s) | Exact domain |
|---|---|---|
| Lemma 1, Hellinger and L1 inequalities | `hellinger_le_divergence`, `l1_sq_le_four_divergence` | Arbitrary finite probability vectors; second vector strictly positive; empirical zeros allowed |
| Lemma 1, chi-square inequality | `divergence_le_chisquare` | Same domain, actual real logarithms with zero empirical contributions |
| Lemma 1, marginal contraction | `l1_pushforward_le` | Arbitrary finite observation map and real vectors |
| Theorem 2 | `covered_marginal_likelihood_bound` | Positive candidate/truth category laws, nonnegative weights, coherent actual pushforwards, actual summed log score |
| Lemma 3, sample law | `product_expectation`, `product_mass` | Literal product law on all finite sample arrays |
| Lemma 3, variance | `histogram_variance`, `histogram_probability` | Literal raw-sample histogram, positive sample count |
| Raw-column likelihood identity | `histogram_score` | Histogram score equals the sum of raw-sample log probabilities |
| Lemma 3, expected regret | `expected_saturated_regret`, `expected_category_regret` | Explicit iid product marginal laws, not assumed moment or regret bounds |
| Theorem 4 | `simultaneous_marginal_risk` | Arbitrary finite joint experiment; all requested marginals use one regret variable |
| Corollary 5, finite-experiment limit | `risk_tends_to_zero` | Real error probabilities satisfying the finite theorem, `K → ∞`, `η/K → 0` |
| Lemma 6 | `spectral_exp_injective` | Two arbitrary orthogonal eigenbases; no simplicity assumption |
| Theorem 7, scale | `normalized_spectral_scale_identifiable` | Equal spectral pair transforms, nonzero distance, weighted mean-rate normalization |
| Theorem 7, observed composition | `joint_pair_identifiable` | Composition recovered from actual row marginals, then distance and generator |
| Theorem 8, competing tree | `quartet_perturbation` | Positive lengths realizing the perturbed path sums |
| Theorem 8, contrast | `quartet_contrast` | A discrepancy in an alternating sum forces a discrepancy in a coordinate |
| Theorem 8, score | `separated_score` | A single category separation dominates global regret and optimization tolerance |
| Theorem 8, tilted law | `tilted_event` | Weighted Cauchy–Schwarz for a finite event of tilted mass at least one half |

## Background boundaries

1. **Indel process to conditional categorical experiment.** The manuscript
   explains why stationary independent ancestral/inserted letters and
   independence of substitutions and indels give each category an iid stationary tree
   marginal. The formal project defines the finite conditional experiment
   by its exact raw-sample product marginals. It does not construct a
   continuous-time indel process. It does prove the subsequent raw samples →
   histogram → likelihood → expected regret → finite error bound chain.
2. **Tree process to pair spectral representation.** The standard stationary
   reversible path law and real symmetric spectral theorem supply the
   orthogonal representation used by the formal theorem. No inverse,
   identifiability or distance-recovery conclusion is assumed in Lean.
3. **Pair distances to a graph tree.** Reduced positive-edge additive-tree
   uniqueness is cited classical background. The formal project recovers
   pair distances and the common generator. It does not rebuild graph trees.
4. **Random genealogy integration.** The main formal probability theorem is
   finite and conditional. Integrating its bounded risk over countable or
   continuous genealogy histories is explained using standard probability,
   not encoded in the Lean source.
5. **Convergence mode.** The numerical limit in Lean gives convergence in probability. The maximal inequality, log determinant formula, independent-block recurrence and deletion construction belong to the paper.

## Independent challenge definitions

The Challenge imports Mathlib. The Solution applies the library proofs to the same definitions. The synchronization script checks definitions and target headers against their sources.
