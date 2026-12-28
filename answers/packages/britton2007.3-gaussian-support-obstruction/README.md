# Profile and marginal support on CFN and Jukes–Cantor quartets

**Partial answer to britton2007.3.** An exact CFN alignment has greater normalized profile than posterior support for the same unique winner over a continuum of known pendant fidelities. With all branches estimated, both CFN and four-state Jukes–Cantor exhibit this reversal with nonvanishing probability at a star and on resolved quartets with internal fidelity $1-h/\sqrt{n}$ for fixed $h>0$. The prior density on fidelities is common, positive and continuous at the star.

[Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).

## Result

For a CFN quartet, fix four equal pendant fidelities, give the three topologies equal prior probability, and put the same uniform prior on internal fidelity `x` in `[0,1]`. This is a proper exponential branch-length prior under `x = exp(-2t)`.

A 50-site alignment contains all 16 binary patterns. At squared pendant fidelity `q = 1/5`, its frequencies equal the generating probabilities for split `12|34` with internal fidelity `x = 1/5`. All three profile maxima are interior, and profiles and integrated likelihoods have the same unique winning topology. Its supports are:

| Quantity | Exact value | Approximation |
|. |. |. |
| Normalized profile support | `86812553324672 / 109689345779633` | 0.7914401595 |
| Posterior support | `109509891155668802086029 / 141408284919918224959117` | 0.7744234450 |
| Difference | Strictly greater than `17/1000` | 0.0170167146 |

The witness has the following robustness properties.

1. **A continuum:** holding the observed alignment fixed, the same strict support reversal and same unique winning topology hold for every `q` in `[3/17,1)`. The proof uses a degree-18 polynomial with 19 positive exact Bernstein coefficients. The expected-frequency identity is asserted only at `q = x = 1/5`.
2. **A 2.5% obstruction:** a surrogate cannot preserve the relevant peaks and integrated masses each to relative error at most `1/40` while satisfying the opposite support order. Any coordinate-based application must preserve the integration measure, including the prior and Jacobian.

## Unknown pendant fidelities

The pendant fidelities are 9/10, 9/10, 3/10, 3/10 in the generating tree. The proof compares the fitted peaks to half-space integrals. At standardized internal scores (1,2,1), the volume ratio lies between 3 and 4 in both models. The middle topology wins under both criteria and has strictly larger profile support. The inequalities persist on an open set. These obstructions rule out a uniform transfer of the support ordering near the star. Fixed resolved generating trees and the bootstrap comparison remain separate questions.

[Britton et al. (2007)](https://doi.org/10.1093/imammb/dqm008) report numerical finite reversals in Tables 1 and 2. See [the literature](docs/LITERATURE.md) and [the geometric obstruction](docs/NEXT_WORK.md).

## Verification and limits

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the finite CFN peak and integral comparisons, the continuum certificate, the surrogate obstruction and the strict comparison of limiting weights under the stated scalar bounds. The joint score limit, localization and boundary integration are manuscript arguments. The Fisher calculation uses exact external arithmetic.

Run the checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The checking scripts use standard-library rational arithmetic for the likelihood and Fisher calculations. The source audit compares copied definitions and target signatures.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Paper and proof correspondence

| Paper result | Lean declarations in namespace `GaussianSupport` |
|. |. |
| CFN pattern probabilities and positivity | `cfn_bridge`, `family_cfn_bridge`, `family_probability_sum`, `family_probability_positive` |
| Full support and exact expected counts | `counts_positive`, `counts_sum`, `exact_expected_counts` |
| Peak bound and exact interior maxima | `weighted_peak_le`, `weighted_peak_lt`, `profile_maxima` |
| Exact integrated likelihoods | `evidence_exact`, backed by polynomial primitives and the fundamental theorem of calculus |
| Exact finite witness | `same_unique_best`, `profile_support_exact`, `posterior_support_exact`, `support_reversal`, `gap_lower_bound` |
| Polynomial sign certificate | `gMass8_integral`, `gMass4_integral`, `robust_bernstein_identity`, `robust_coefficient_positive`, `kernel_mass_reversal` |
| Continuum of genuine CFN models | `family_normalization`, `family_scale_positive`, `family_parameter_range`, `kernel8_peak`, `kernel4_peak`, `continuum_same_unique_best`, `continuum_support_reversal` |
| 2.5% surrogate obstruction | `no_close_B_surrogate` |

## Local verification

[Verification instructions](SUBMISSION.md), [proof scope](docs/independent-review.md) and [source bundle](submission.zip).
