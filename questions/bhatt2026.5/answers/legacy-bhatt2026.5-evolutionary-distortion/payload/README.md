# Evolutionary correlations and tropical tree distance

**Result status: Partial.** The stated calibrated kernel classes are characterized; a general biological interpretation for arbitrary evolutionary models remains open.

**Question:** `bhatt2026.5`, Bhatt et al. (2026), *Phylogenetics in a Warm Place: Computational Aspects of the Tropical Grassmannian*, [Section 4](https://doi.org/10.1007/s11538-026-01773-6): clarify the biological interpretation of the tropical metric.

**Result:** an exact characterization of when evolutionary correlation profiles calibrate tropical tree distance, with sharp constants, a model-class rigidity theorem, positive-tree obstructions, and a computable observation-error interval. This is a model-specific partial answer to the broad question.

**Verification:** complete Lean proof scripts are **source-reviewed and uncompiled**. Exact independent checks and literal statement/definition checks pass. No successful elaboration, kernel verification, executable axiom audit, Comparator/NanoDa run, human review, or Palomar submission is claimed.

## Main conclusions

For path-distance vectors `u,v`, let `d_tr(u,v)` be the range of their coordinate differences. A stationary reversible substitution model has normalized eigenmode correlations `f(t) = exp(-r t)`; site-rate variation replaces the exponential by a mixture. Write `g(t) = -log f(t)` and compare positive correlation profiles with Hilbert distance.

1. **Exact calibration criterion.** If `u,v` have the same physical diameter and all pair distances lie in `[L,H]`, then

   ```text
   a d_tr(u,v) <= d_H(f(u),f(v)) <= b d_tr(u,v)
   ```

   holds whenever every scalar secant of `g` on `[L,H]` lies between `a` and `b`. This condition is also necessary: three-leaf cherry trees already force all secants. For differentiable kernels, the admissible constants are exactly the bounds on `g'`, including the endpoints.

2. **Only exponentials respect the projective quotient.** For positive nonincreasing kernels with `f(0)=1`, even preserving zero distance between uniformly shifted three-leaf trees forces `f(t)=exp(-r t)`. The proof needs monotonicity, not smoothness. The cone includes its nonnegative boundary. Every nonconstant finite mixture actually fails on every positive uniform shift of every nonstar three-leaf cherry tree.

3. **Sharp finite-mixture constants.** For positive weights `w_j` and nonnegative supported rates `r_j`, define

   ```text
   F(t)     = sum_j w_j exp(-r_j t)
   theta(t) = sum_j w_j r_j exp(-r_j t) / F(t).
   ```

   The optimal lower constant is `theta(H)`; the optimal upper constant is `theta(L)`. The derivative of `theta` is minus the posterior rate variance. Its limit is the smallest supported rate. Consequently the largest lower constant uniform over all common-diameter slices is exactly `min_j r_j`. A positive such constant exists precisely when all supported rates are positive.

4. **The diameter condition is indispensable in both directions.** Mixed rates can give positive correlation distance between trees at tropical distance zero. Conversely, under `F(t)=(1+exp(-t))/2`, the positive ultrametrics

   ```text
   u = (log 2,      log 4, log 4)
   v = (log(20/7),  log 8, log 8)
   ```

   have tropical distance `log(7/5)>0`, while the correlation profile of `v` is exactly `9/10` times that of `u`, giving Hilbert distance zero.

5. **Gamma rates saturate even without invariant sites.** For mean-one gamma rates of shape `alpha`, the exact constants are `alpha/(alpha+H)` and `alpha/(alpha+L)`. For every positive tolerance there are positive, equal-diameter three-leaf trees at tropical distance one whose correlation distance is smaller than that tolerance. The proof gives their coordinates explicitly.

6. **Sharp observation-error calibration.** Relative errors bounded by `delta<1` in each of the two correlation profiles cause Hilbert-distance error at most

   ```text
   E = 2 log((1+delta)/(1-delta)).
   ```

   The factor two is sharp. With observed distance `Dhat`, the finite-mixture tree-distance interval is

   ```text
   [ max(0, (Dhat-E)/theta(L)), (Dhat+E)/theta(H) ].
   ```

   This requires the common physical calibration and `theta(H)>0`. The paper explains how the classical Hoeffding inequality supplies a relative-error event from independent sequence sites. That existing probability theorem and the standard CTMC spectral identity are credited background, not Lean targets.

## Scope and novelty audit

The source paper already gives a spread-of-divergence-times interpretation in Section 2.1. [Aliatimis et al. (2024)](https://doi.org/10.1007/s11538-024-01327-8) give related divergence-discrepancy examples. Neither is claimed as new here.

[Penn et al. (2025)](https://doi.org/10.1007/s11538-024-01403-z), especially Sections 3.3–3.4, provide the eigenvalue and rate-mixture observation model and modern GTR applications. [Waddell–Steel (1997)](https://doi.org/10.1006/mpev.1997.0452) are earlier rates-across-sites background. [Monod et al. (2026)](https://doi.org/10.1007/s10013-026-00795-w) treat the Hilbert/tropical geometry and statistical setting. [Hoeffding (1963)](https://doi.org/10.1080/01621459.1963.10500830) supplies the cited concentration inequality.

The logarithm/exponential identity, monotone Cauchy rigidity, spectral covariance, Laplace transforms, and posterior variance identity are classical ingredients. The contribution is the exact tree-calibration characterization and its sharp model-class boundaries, the strictly positive tree obstructions, and the resulting deterministic observation interval. Primary-source searches did not locate this precise collection of results; independent human novelty review remains pending.

The same substitution generator, normalized eigenmode, and site-rate law must apply to the two compared trees. The positive bounds require a **common physical diameter**, rather than arbitrary projective normalization of measured correlations. The result does not handle unknown model parameters, arbitrary branch-dependent substitution matrices, full sequence likelihood distance, or every continuous rate distribution. The generic secant criterion can be applied to other kernels once their scalar bounds are established. The original broad biological-interpretation question remains open outside this model.

## Contents and formal alignment

| File or module | Contents |
|---|---|
| `docs/paper.tex` | Complete research manuscript with proofs and background boundaries |
| `lean/EvolutionaryDistortion/Defs.lean` | Independent finite-coordinate, mixture, and kernel definitions |
| `Range.lean` | Range metric, exponentials, diameter normalization, actual three-leaf vectors |
| `Calibration.lean` | Full common-diameter bridge, necessary/sufficient secants and derivative bounds |
| `Rigidity.lean` | Monotone Cauchy extension and exact projective kernel characterization |
| `Mixtures.lean` | Finite-sum derivatives, posterior variance, sharp constants, rate limit and model rigidity |
| `Obstructions.lean` | Positive clock-shift failure and exact proportional-profile counterexample |
| `Noise.lean` | Sharp relative-error bound and complete calibrated interval |
| `Gamma.lean` | Gamma constants and positive common-diameter saturation witnesses |
| `lean/palomar/EvolutionaryDistortion/` | Independent Challenge, Solution, Comparator configuration and v0.4 metadata |
| `checks/calibrate.py` | Decimal reference calculator for finite mixtures and gamma models |
| `checks/verify.py` | Independent exact checks with rational logarithm enclosures |

The Challenge imports only Mathlib and contains a literal copy of all shared definitions. Its 26 targets have signatures copied directly from the proof library. The Solution imports the proved source modules and supplies those same statements. Only the independent Challenge contains intended proof holes. The proof library and Solution contain no `sorry`, `admit`, custom axiom, or `native_decide`.

The proof draft uses Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, following the reference layout. The complete pinned Mathlib source was inspected for the derivative, finite-sum, continuity, and limit APIs; compilation was not run.

## Reproduction

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge.py --check
python checks/calibrate.py checks/example.json
```

The exact checks passed:

| Independent check | Count |
|---|---:|
| Rational generic common-diameter calibrations | 2,000 |
| Exact sharp three-taxon secants | 2 |
| Posterior-variance and monotonicity identities | 60 |
| Minimum-rate limit cases | 4 |
| Mixture-tree inequalities with certified logarithm intervals | 924 |
| Positive uniform-shift obstructions | 9 |
| Exact uncalibrated examples | 2 |
| Certified positive gamma saturation witnesses | 16 |
| Exact relative-noise inequalities | 1,500 |
| Sharp noise-factor examples | 4 |

The logarithm checker uses the rational series for `2 atanh((x-1)/(x+1))` with a rigorous tail bound after reducing the argument to `[1,2]`. It does not use floating-point logarithms to certify inequalities. These finite checks supplement the proofs.

The separate reference calculator uses 70-digit rounded `Decimal` arithmetic. It cancels the common minimum-rate exponential to avoid a vanishing mixture denominator at large distances. Its numerical interval endpoints are approximations, not certified outward enclosures; the exact checker and mathematical interval theorem are separate from that implementation.

Future kernel verification, which has **not** been performed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The declared Comparator/NanoDa checks must also be run in the submission environment. The supplied metadata and scripts prepare a reviewable submission package; they do not represent an accepted or already-submitted Palomar result.

AI research agents drafted the mathematical argument, paper, Lean sources, and checks. No human maintainer is represented as having endorsed the proof or novelty line by line.
