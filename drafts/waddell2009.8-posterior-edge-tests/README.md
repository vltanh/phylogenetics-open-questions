# Exact conditional calibration of posterior edge tests

**Question:** `waddell2009.8`, evolutionary models in gene-tree estimation.
**Status:** substantial partial answer for the CFN model. Draft paper and mathematically reviewed Lean proof source; **Lean was not compiled**.

## Results

- **Every finite CFN tree:** an exact conditional test for the actual fitted posterior-edge statistic, including topology selection that depends only on complementary-pattern totals. Conditional orientations are uniform; ties are handled conservatively.
- **Every positive unequal three-leaf branch triple:** the statistic vanishes exactly when all four complementary-pattern count pairs balance. The posterior residual map retains all four odd directions.
- **A strictly interior example:** exact covariance and quadratic matrices have trace constants `57/14` and `1191/98`. The standard Gaussian implication is incompatible with an ordinary chi-square law. That asymptotic implication is discussed as standard background, outside the finite Lean theorem scope.
- **Exact implementation:** the fitted statistic is rational in integer counts despite square roots in fitted branch parameters. The reference program computes its conditional tail with rational comparisons and integer binomial weights.

The original question for arbitrary four-state GTR models remains open. The conditional test detects failures of global complement symmetry; it cannot diagnose misspecification that preserves that symmetry.

## Reproduce

```sh
python checks/verify.py
python checks/exact_test.py 6 1 2 1 1 2 0 3
python lean/scripts/sync_submission.py --check
```

The example has `Q = 6989/588`, exact `p = 607/16384`, and 512 split vectors. Input ordering is `+++, ---, ++-, --+, +-+, -+-, +--, -++`. The program rejects strata without the stated positive interior CFN fit.

The checker independently sums actual latent-root probabilities for 27 unequal positive-rate models, verifies posterior and Pearson identities, symbolically checks the cubic coefficient, calculates the covariance polynomial, and enumerates an entire exact conditional null stratum. `checks/results.json` records the results.

## Paper and proof correspondence

| Paper result | Canonical Lean declarations |
|---|---|
| Theorem 1: actual positive ML fit | `positive_square_root_reconstruction`, `reconstructed_rates_interior`, `pair_fit_reconstruction`, `likelihood_discards_orientation`, `paired_fit_optimal` |
| Theorem 2: posterior table and exact residual formula | `pattern_probability`, `posterior_root_formula`, `posterior_cell_bayes`, `posterior_cell_expansion`, `pearson_reduction` |
| Theorem 2: full unequal-branch kernel | `cubic_coefficient_formula`, `cubic_coefficient_negative`, `pearson_zero_iff_antipodal` |
| Proposition 3: exact interior covariance and quadratic forms | `half_pearson_matrix`, `half_covariance_entries`, `half_trace`, `half_second_trace`, `half_moment_mismatch`, `half_cov_inverse`, `half_whitening` |
| Theorem 4: any-tree model symmetry and conditional validity | `marginal_flip`, `conditional_uniform`, `tail_rank_bound`, `exact_conditional_size`, `grouped_orientation_count`, `grouped_orientation_total` |
| Proposition 5: exact rational computation | `scaled_posterior_identity`, `rational_evaluation` |

`Defs.lean` contains actual latent-state probabilities, posterior cells, fitted likelihoods, the tree factorization, finite conditional masses and the implemented rational statistic. Main model-to-result bridges are proved; they are not hypotheses of an abstract certificate structure. The all-tree result uses the sign invariance of the actual CFN factorization and a bijection of hidden assignments.

## Palomar package

The pinned Lean project includes 27 independent Challenge/Solution targets, copied canonical definitions, a strict comparator configuration, v0.4 metadata, and an axiom audit script. `sync_submission.py --check` verifies that every independent definition and theorem signature matches the canonical source. The deliberate `sorry` placeholders occur only in the Challenge; production and Solution source contain none.

Preparation is complete at the source level. Compilation, kernel checks, Comparator/NanoDa execution and external Palomar submission have **not** been performed. The paper does not claim that the asymptotic CLT or the characteristic-polynomial computation is a Lean theorem; the new formal results are the stated finite identities and exact conditional counting theorem.

The exact triple implementation uses `O(N^4)` rational score evaluations after precomputing binomial rows. This is an arithmetic-operation bound, not a constant-bit-cost claim. Large-tree exact enumeration can be exponential in the number of represented pattern pairs.

See `docs/source-audit.md` for prior work, the published resolution that caused the initial candidate to be skipped, and the remaining scope.

## Archive and submission entry point

See [SUBMISSION.md](SUBMISSION.md) for project paths, reproducible checks and optional kernel-validation commands.
The complete source package is [submission.zip](submission.zip), with SHA-256 manifests.
The additional review record is [docs/review.md](docs/review.md).
