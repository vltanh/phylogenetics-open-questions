# The complete prior-sensitivity region of local quartet posteriors

Research draft for **`sayyari2016.5` (2016)**: how branch-length priors affect local branch support. The [paper](docs/paper.pdf) and [TeX](docs/paper.tex) give the full proof. This is a **source-reviewed, uncompiled Lean draft** and a prepared Palomar package. The original broader question remains partial.

## Result

For observed counts `c1 > c2 > c3`, set `α = (c1-c3)/(c2-c3)`. Under the published local MSC likelihood and a common branch-length prior, write `x = P2/P3` and `y = P1/P3`.

- Over **all priors on strictly positive finite branch lengths**, the posterior region is exactly `x > 1`, `y ≥ x^α`, with posterior vector `(y,x,1)/(1+x+y)`.
- **Every vector has a prior witness on at most two strictly positive finite lengths.** Thus a prior with an arbitrary continuous distribution cannot reach any additional vector.
- On a prescribed branch interval `[T0,T1]`, let `l = (3 exp(T0)-2)^(c2-c3)` and `u = (3 exp(T1)-2)^(c2-c3)`. The exact region adds `l ≤ x ≤ u` and the upper bound given by the chord of `z ↦ z^α` through `l,u`.
- Allowing a point prior at zero length adds the uniform posterior. Tied-count cases and known unequal positive topology prior weights have explicit reductions.
- Counts may be fractional: this characterizes the local likelihood calculation, without claiming a multinomial sampling law for dependent quartet averages.

The proof reweights the actual branch prior by the lowest-count likelihood and reduces posterior odds to two moments. Jensen gives the lower boundary; the endpoint chord gives the bounded upper boundary; an intermediate value argument constructs a two-atom witness, which is converted back to an original branch prior by inverse likelihood weighting.

Classical Bayes reweighting, Jensen's inequality and convex moment theory are credited. The contribution is their complete explicit specialization and constructive inverse for this local phylogenetic likelihood. Exhaustive bibliographic priority and independent human review remain pending.

## Files

| Path | Contents |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Six-page manuscript, model, complete proof and formal correspondence |
| `lean/PriorRegion/` | Definitions, arbitrary-prior moment inequalities, Bayes reweighting and two-atom realization |
| `lean/palomar/PriorRegion/` | Independent Challenge/Solution, 50 matching targets, comparator and v0.4 metadata |
| `checks/prior_region.py` | Floating-point inverse-prior calculator with independent Bayes replay |
| `checks/verify.py` | Exact rational checks and fractional-count replay tests |
| `docs/SOURCES.md`, `docs/REVIEW.md` | Selection, source audit, proof boundary and remaining work |
| `SUBMISSION.md` | Submission paths and commands for later kernel verification |
| `submission.zip`, `SHA256SUMS` | Reproducible complete package and source hashes |

## Reproduce the completed checks

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/prior_region.py --counts 12 7 2 --target .7 .2 .1 --lower 0 --upper 1
python checks/package.py
```

The independent checker passes **560 exact prior cases, 896 exact inverse-prior cases, and 120 fractional-count inverse replays**. Definitions and all 50 Challenge/Solution target headers match the library. The official v0.4 metadata schema validates. The PDF was rendered and visually checked. Archive members and hashes are checked byte for byte.

The example target `(0.7,0.2,0.1)` is attainable for counts `(12,7,2)`; the calculator gives branch lengths approximately `(0,0.1191834358)` and prior masses `(0.3185453837,0.6814546163)`. The equally ordered vector `(0.45,0.40,0.15)` is impossible for every common prior. Its corrected odds violate `y ≥ x²`.

## Paper–Lean correspondence

| Paper | Main declarations |
|---|---|
| Theorem 1, bounded exact region | `prior_region_necessity`, `power_moment_iff`, `inverse_bayes_two_atoms`, `inverse_prior_weights`, `branchCoordinate_inverse`, `branchCoordinate_interval` |
| Theorem 2, unrestricted positive lengths | `positive_integral_region`, `unbounded_integral_region`, `unbounded_moment_iff`, `positive_two_atom_exists`, `branchCoordinate_pos` |
| Lemma 3, convex moment strip | `integral_moment_bounds`, `two_atom_of_strip`, `two_atom_moment_iff` |
| Lemma 4, actual Bayes transform | `integral_tilt`, `tilt_probability`, `bayes_moments`, `integrable_tilt`, `likelihood_factor`, `msc_likelihood_identity`, `msc_odds_parameter` |
| Proposition 5, ties and topology priors | `corrected_topology_odds`, `positive_tied_top_attainment`, `positive_tied_bottom_attainment`, `strict_mean_gt_one`, `posterior_tied_top`, `posterior_tied_bottom`, `posterior_uniform` |
| Single-point prior criterion | `point_prior_iff`, `branchCoordinate_inverse` |

Every statement has a complete proof script; only the independent Challenge has intentional proof placeholders. No solution admits or custom axioms were found by the source scan. **Lean elaboration, kernel verification, runtime axiom inspection, Comparator and NanoDa have not run.** These are not machine-verified claims. No Palomar submission or acceptance is claimed.

## Scope still open

The exact trajectory as only the Yule parameter `λ` varies, the biological adequacy of particular priors, joint priors coupling different branches, and topology-dependent conditional branch priors remain outside this result. So do gene-tree estimation error, uncertainty in the four surrounding clusters and calibration under within-locus or between-locus dependence.

## Credits and license

The-Anh Vu-Le directed the task. OpenAI Codex developed the proof, source draft, paper and checks. No human has reviewed the work line by line. Apache-2.0, as in the parent repository.
