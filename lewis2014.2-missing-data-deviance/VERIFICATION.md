# Verification and correspondence

## Precise status

**Partial catalogue result; scoped theorems Claimed.** Proof sources have been reviewed mathematically and against the pinned Mathlib source API. **No Lean compilation, kernel check, Comparator run, Nanoda run, or Palomar acceptance has occurred.** The phrase “verified draft” here refers to source review, independent finite checks, and synchronization only.

The library and Solution have no `sorry`, `admit`, custom `axiom`, `native_decide`, unsafe proof shortcut, or `implemented_by`. Challenge intentionally has one hole per selected target. Static absence checks do not certify that the scripts elaborate.

## Formal scope

`Defs.lean` defines finite probability laws, expected categorical deviance, count histograms, compromise actions, exact and fractional scores, Bernoulli outcome words, recurrence coefficients, subset masses, and explicit JC witness formulas. Paper histograms have finite support even for a continuous posterior; executable posterior integration is represented by finite weighted draws.

The optimization theorem covers same-total references whose shifted entries are nonnegative and positive on positive expected support. This is at least as broad as nonnegative reference histograms. Invalid zero references are excluded, rather than relying on Lean's totalized `Real.log 0` to assign a finite loss. Zero count terms are zero. All claims of uniqueness use `c>0` and `φ>0`; the equality characterization does not incorrectly collapse when either weight is zero.

The code and mathematical proof assume conditional independence of sites for count convolution, **not** posterior independence of sites or independence between bins. The conditional law is mixed after its entropy moment is computed. Ordinary phylogenetic pruning is a credited external foundation; the formal subset theorem starts from the finite assignment weights it calculates. Python tree recursion is not extracted from Lean.

## Paper–Lean–implementation map

| Paper | Lean declarations | Executable correspondence |
|---|---|---|
| Theorem 1, exact optimizer | `expected_loss_closed`, `risk_closed`, `score_is_risk`, `risk_gap`, `score_minimizes`, `score_unique_minimizer` | `optimize`, direct expected-loss oracle |
| Theorem 2, fractional exactness | `scalar_jensen_zero_iff`, `jensen_gap_zero_iff`, `fractional_correction`, `fractional_lower_bound`, `fractional_exact_iff` | `completion_penalty`; deterministic and random histogram checks |
| Proposition 3, decomposition | `score_decomposition`, `jensen_gap_nonneg`, `mean_mismatch_nonneg` | `predictive_penalty`, `completion_penalty`, `mean_mismatch` |
| Proposition 4, subset extraction | `subset_zeta`, `presence_inversion`, `presence_nonneg`, `presence_total`, `conditional_presence_total`, `presence_empty` | `presence_probabilities`, independent full vertex-state enumeration |
| Proposition 5, count calculation | `coeff_eq_enumeration`, `count_expectation_exact`, `count_entropy_exact`, `coeff_total`, `coeff_nonneg`, `mixture_count_expectation` | `poisson_binomial`, `conditional_moments`, `mixture_moments` |
| Shared-parameter counterexample | `posterior_average_is_not_product` | shared Bernoulli parameter check |
| DP arithmetic count | `dp_triangle` | sequential triangular recurrence; ordinary pruning cost cited |
| Theorem 6, observed-law invariance | `expect_pushforward`, `expect_invariant_of_pushforward`, `masked_score_invariant`, `deterministic_score_zero` | `masked_score`, `phylogenetic_score(masked=True)` |
| Theorem 7, positive JC witness | `jc_pair_formula`, `jc_observed_marginal`, `jc_predictive_bins`, `jc_completion_bins`, `mean_oneHot`, `entropyMoment_oneHot`, `jc_compromise`, `jc_scores_are_general` | `equal_input`, `two_taxon_example`, rational witness formula |
| Theorem 7, strict margins | `log_atanh_bounds`, `log_reduction_bounds`, `witness_log_0` through `witness_log_25`, `raw_ranking_reversal`, `phycas_ranking_reversal` | rational atanh-series bounds with 8 terms and range reduction |
| Phycas convention | `phycas_scaling` | `epsilon=1/B`, `scale=2*n/(n+1)` |

`jc_predictive_bins` and `jc_completion_bins` link the witness histogram laws to actual two-tip JC pair probabilities. `jc_scores_are_general` links its closed formulas to the general score. Thus the numerical witness is not an unrelated entropy formula.

## Independent checks

`python checks/verify.py` checks:

- **1,944 tree cases:** full independent enumeration of every vertex state on a three-tip tree versus restricted pruning/subset extraction. Includes two/four states, unequal branches, nonuniform roots, varied known/missing/ambiguous evidence, and every counted-tip subset.
- **1,101 count cases:** explicit binary outcome enumeration versus the Poisson–binomial recursion, including probabilities 0 and 1 and additional rational inputs.
- **270 expected-risk comparisons:** full categorical alignment enumeration, with posterior mixing after products, versus the optimizer and score decomposition; tests nontrivial posterior draws, loss weights, and pseudocounts.
- **8 interface checks:** one-site raw/Phycas calls, entirely missing data, and complete-data agreement between augmentation and mask-matched scoring.
- **26 rational logarithm arguments:** exact `Fraction` calculations, a proved logarithm-series remainder, and outward bounds certify ranking margins. Floating point is used only for readable output and reference-code logs, not as the justification of the strict witness margins.

The generator emits the same interval proof constants in `Witness.lean`. `results.json` records results. No finite enumeration is offered as a proof of the all-size theorems; those have mathematical and Lean draft arguments.

## Toolchain and package

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `v4.37.0-rc1`, commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- `lake-manifest.json` is inherited from the requested Fischer–Pott reference layout, with project name updated.
- Source signatures inspected include strict Jensen equality, convexity of `x log x`, log-series remainder, finite-product sums, and subset-cardinality lemmas.
- `lean/scripts/package.py --check` compares the shared definitions and theorem headers exactly, checks admission policy, and checks the pinned toolchain/manifest. It does not invoke Lean.
- `--sync` regenerates Challenge/Solution after intentional source changes; `--archive` builds a deterministic ZIP and SHA-256 manifest.
- `lean/scripts/Audit.lean` records intended future `#print axioms` commands. They have not been executed. Standard axioms permitted by Comparator are `propext`, `Quot.sound`, and `Classical.choice`; the actual imported-axiom closure awaits compilation.

To perform a future machine check, obtain the pinned toolchain and dependencies, run `lake build`, and run Comparator against `lean/palomar/MissingGG/comparator.json`. These are instructions for future verification, not actions already performed.
