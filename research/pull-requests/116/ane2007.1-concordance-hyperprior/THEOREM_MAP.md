# Manuscript–Lean correspondence

All Lean statements use real-valued nonnegative measurable kernels and the actual finite likelihood matrix. `MinimumExponent` specifies the least count of first appearances after the initial topology; it does not assume any likelihood bound or integrability conclusion.

| Manuscript result | Lean declaration(s) | Proof |
|---|---|---|
| Model (1)–(2) | `UrnStep.kernel`, `topologyModel`, `DataEvidence` | Finite sums over all GTMs; previous occurrences computed from the GTM |
| Theorem 1, lower and upper bounds at zero | `evidence_small_bounds` | Factor bounds, finite products, least positive-support exponent |
| Theorem 1, bounds at infinity | `evidence_large_bounds` | Factor bounds and one positive summand |
| Theorem 1, positivity | `evidence_pos` | Positive summand in a finite nonnegative sum |
| Theorem 2, finite normalizer | `posterior_integrable_iff`, `data_posterior_integrable_iff` | Two-sided integral comparison on the disjoint endpoint regions |
| Theorem 2, positive normalizer | `normalizer_positive_iff` | Equality of supports and the nonnegative-integral positivity criterion |
| Corollary 3, constant-map exponent | `common_support_exponent_zero` | Every subsequent appearance of a constant map is repeated |
| Corollary 3, propriety equivalence | `common_support_propriety` | Theorem 2 with exponent zero |
| Pairwise concordance coordinate | `normalized_pairwise_concordance` | Rational identity; prior pair probability is cited model background |
| Proposition 4, product expansion | `table_expansion` | Expand the product over all subsets |
| Proposition 4, independent indicator factors | `bernoulli_factor` | Exact normalized generating-factor identity |
| Proposition 4, Gamma mixture | `concordance_prior_mixture` | Mathlib's Gamma integral at shape 2 |
| Proposition 4, concentration factor | `concentration_conditional` | Split the exponent, with all constant factors explicit |
| Proposition 4, rate factor | `rate_conditional` | Split the exponent |
| Proposition 4, Beta factor | `beta_conditional` | Split the exponent |
| Proposition 4, positive rates | `conditional_rates_positive` | `log u < 0` on `(0,1)` |

The paper's exponent is defined by first appearances, exactly as in Lean. Its minimum-support-cover interpretation is an explanatory restatement: one distinct topology per first appearance, assignments and meeting sets convert by choosing one supported topology per gene. No complexity theorem for finding this minimum is claimed.

Classical background, explicitly identified in the manuscript: the Pólya-urn representation of a finite Dirichlet prior; the ordinary power-integral test; change of variables for `ρ=1/(1+α)`; Gamma/Beta kernel normalization. Distribution simulation and an end-to-end MCMC correctness/mixing theorem are not formalized or claimed as new numbered results. The supplied update follows the three exact conditional factors and the cited normalizations.
