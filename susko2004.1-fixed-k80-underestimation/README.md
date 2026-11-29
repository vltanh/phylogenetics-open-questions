# Spectral brackets and underestimation for fixed K80 distances

**Question:** `susko2004.1`, Susko, Inagaki and Roger (2004), p. 1634,
[DOI 10.1093/molbev/msh159](https://doi.org/10.1093/molbev/msh159).

**Scope: partial answer.** The fixed-K80 case is proved for arbitrary probability distributions of nonnegative
site rates with finite mean one, including continuous laws and invariant sites. Unequal-frequency
HKY85 and empirical amino-acid rate matrices remain open here.

## Result

Fix any transition/transversion ratio `κ ≥ 0`, and set `m=(κ+1)/2`. From the observed
fractions of identical pairs, transitions and transversions, form
`B=1−2·p_transversion` and `C=p_identical−p_transition`.
When `0<B<1` and `0<C<1`, **every positive local or global likelihood optimum lies between**

`−log B` and `−log C / m`.

This is a computable interval for fixed-matrix pairwise likelihood optimization; no
unimodality assumption is used. These are scaled time units. Multiply both endpoints by
`(κ+2)/4` to obtain expected substitutions per site.

For any nonnegative rate distribution of finite mean one generated at scaled distance `t>0`, both spectral
distances are at most `t`, and the likelihood score is strictly negative at every `s>t`.
Thus **no positive population-likelihood optimum overestimates the true distance**.
Finite, countable, continuous and mixed laws are covered; no finite support, density,
boundedness, or second moment is required. Invariant sites are allowed.
This does not assert that every finite-sample estimate is below its unknown true distance.

The original paper's free-K2P result permits the rate matrix to change when fitting the data.
This proof keeps the ratio fixed and checks the actual one-dimensional likelihood score.
The manuscript includes motivation, prior work, exact model formulas, proofs and remaining scope.

## Files

- [Manuscript](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- [Definitions](lean/FixedK80/Defs.lean), [main proof](lean/FixedK80/Main.lean),
  [explicit stochastic model and finite-mixture bridge](lean/FixedK80/Model.lean),
  [arbitrary probability-law extension](lean/FixedK80/Probability.lean).
- [Independent exact checks](checks/verify.py).
- [Palomar challenge](lean/palomar/FixedK80/Challenge.lean),
  [solution](lean/palomar/FixedK80/Solution.lean),
  [metadata](lean/palomar/FixedK80/formalization.yaml),
  [comparator configuration](lean/palomar/FixedK80/comparator.json).

## Verification

The project pins Lean `v4.37.0-rc1` and Mathlib in its manifest. On a fresh checkout:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FixedK80/comparator.json
cd ..
python checks/verify.py
```

[CI run 46273332465](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273332465/job/141378923458)
verified the complete project, including arbitrary probability laws, at commit `9a3a573`: the Lean build, production and submission
axiom audits, Palomar statement comparison, NanoDa kernel check, and Lean default kernel
check all passed. All seven Palomar obligations passed strict comparison.
The audited results depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The comparator command requires `bubblewrap`, installed by the CI workflow.

The exact checker passes 108 rational cases, including the transition-free boundary,
invariant sites and fractional rates. It verifies stochasticity, the semigroup identity,
the score decomposition and sign conclusions. It supplements the general Lean proof.
The Challenge contains seven intentional `sorry` obligations; library and Solution have none.
The package is ready for submission review; no Palomar submission has been made.

## Coverage and limits

| Paper | Lean |
| --- | --- |
| Stochastic K80 model | `kernel_mul`, `kernel_row_sum`, `transition_semigroup`, `transition_at_zero`, `transition_nonneg`, `transition_pos`, `transition_derivative_at_zero` |
| True pair likelihood and rate mixture | `pair_likelihood_eq`, `mixture_kernel` |
| Score factorization and coefficient signs | `score_decomposition`, `coefficients_sign` |
| Computable bracket | `local_max_log_bracket` |
| Finite-mixture Jensen inequality | `finite_laplace_lower` |
| Arbitrary probability-law Laplace bound and model bridge | `probability_laplace_integrable`, `probability_laplace_lower`, `probability_mixture_kernel` |
| Negative score beyond truth | `mixture_score_negative`, `probability_score_negative` |
| Exclusion of overestimating optima | `local_max_no_overestimate`, `global_max_no_overestimate`, `probability_local_max_no_overestimate`, `probability_global_max_no_overestimate` |

The original question is not closed. General unequal-frequency HKY85, PAM and other empirical
amino-acid models are not included. The proof does not assert existence
or uniqueness of an optimum. No statistical finite-sample error bound is claimed.

The proof, code and manuscript were developed with OpenAI Codex and await human review.
No Palomar submission or author endorsement has been made.
