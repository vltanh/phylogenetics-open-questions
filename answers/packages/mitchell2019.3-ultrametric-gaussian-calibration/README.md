# Sharp Gaussian calibration of three-point ultrametric tests

**Question:** `mitchell2019.3` (Mitchell–Allman–Rhodes, 2019). **Catalogue status: Partial.**

This package settles the stated **Gaussian experiment with known positive-definite covariance and a relaxed three-point null**. The original question for arbitrary evolutionary-distance estimators remains open. The draft does not assert that plugging in an estimated covariance preserves its finite-sample guarantee.

## Result

Let `D ~ N₃(θ, Σ)` and let the null require the largest two components of `θ` to coincide. Write `s_jk² = Var(D_j − D_k)`. If `j` is an observed maximum, the exact twice-log-likelihood statistic is

`T(D) = min_{k ≠ j} (D_j − D_k)² / s_jk²`.

No inverse covariance matrix is needed to evaluate it. Its exact finite-parameter law is a sum of **three bivariate normal upper tails**, including at the star. For every known positive-definite covariance,

`sup_{θ in the null} Pθ(T > r²) = 2 Φ(−r)`.

Thus the χ²₁ upper tail is a **sharp uniform calibration** for this statistic. It can be conservative at a star; the star is not asserted to be least favorable. The proof applies to every closed Gaussian null whose complement consists of finitely many disjoint open convex cells. Gaussian isoperimetry is the credited classical input.

An optional Berger–Boos confidence-envelope algorithm uses one-dimensional nuisance grids with explicit shift and quadrature error bounds. It is an optional valid rule in the exact-special-function model, not a claim of uniformly greater power.

## Scope

- The covariance is that of the observed distance estimator, including its sample-size scaling.
- The common distance height may be any real number. Nonnegative physical ultrametric distances are a subset, so the uniform test is valid there; the statistic is not the likelihood ratio with the extra positivity constraint imposed.
- Known covariance and exact Gaussian observations are substantive assumptions.
- Standard Gaussian construction/whitening, Borell isoperimetry, separation, the Gaussian CDF calculation, Gaussian linear-image and total-variation laws, and bounded-convergence specialization are explicit background interfaces. They are not new axioms or disguised assumptions of the full conclusion.
- **Lean remains source-reviewed and uncompiled.** The formal targets are the actual polyhedral distance certificate, the three-point/ray and score laws, the equality of actual tail-event probabilities, covariance square completions, the pointwise resolved-gap limit, the finite-measure convex transfer, and the finite-grid/confidence assembly. Section 5 of the paper gives the exact map.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: five-page draft, including full mathematical proofs and formal-scope table.
- `lean/UltrametricGaussian/`: 25 complete theorem bodies and definitions.
- `lean/palomar/UltrametricGaussian/`: independent Challenge definitions and 25 matching target statements, Solution proof replay, official-v0.4 metadata, and Comparator configuration.
- `checks/calibrate.py`: exact rational statistic and certified rational uniform p-value enclosure; optional floating-point adaptive prototype.
- `checks/verify.py`: independent exact profile oracle and numerical regressions.
- `SOURCES.md`, `STATUS.md`, `checks/VERIFICATION.md`: screening, attribution, checks, and remaining work.
- `SUBMISSION.md`: package and future validation instructions. The package has not been submitted externally.

## Reproduce

The default calculator uses only the Python standard library:

```bash
python checks/calibrate.py --data '[6,3,2]' --cov '[[1,0,0],[0,1,0],[0,0,1]]' --alpha 0.05
```

It returns `T = 9/2` and a rigorous rational interval around `0.033894853524689274`. The decision compares the rational upper endpoint with the chosen rational significance level.

For the optional adaptive prototype and all regression checks:

```bash
python -m pip install -r checks/requirements.txt
python checks/calibrate.py --adaptive
python checks/verify.py
python checks/check_sources.py
python checks/check_package.py
python checks/independent_profile.py
python checks/build_submission.py
```

The adaptive output explicitly says `floating_point_rounding_enclosed: false`. Its analytic bounds control gridding and quadrature; SciPy rounding is not enclosed. The default uniform calculator uses exact Fraction arithmetic, alternating-series bounds and integer square roots instead.

Future Lean validation, **not performed in this draft**:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
comparator --config palomar/UltrametricGaussian/comparator.json
```

Use the Comparator CLI supported by the installed pinned tool; the last command is a workflow placeholder, not a report of an executed run. Toolchain `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned in the project files.

## Prior work and remaining work

PR #55 already treats `mitchell2019.2` with exact topology-frequency tests; it was excluded. The repository audit found no earlier work on this exact question. Literature screening credits Mitchell–Allman–Rhodes, Gu–Li, Borell, and Berger–Boos; no exhaustive priority certification is claimed.

The next substantive goal is a uniform theorem for a specified sequence-derived distance estimator with an estimated covariance, explicitly controlling neighborhoods of the star. Dependence among loci and additional physical boundaries also need model-specific treatment.

AI-assisted draft prepared with GPT-6 Astra Pro and OpenAI Codex. No external human review, kernel acceptance, executed Comparator/NanoDa audit, or Palomar acceptance is claimed.
