# Exact calibration of a pendant-normalized quartet split filter

**Question:** `yang2014-quartetbased.3` (Yang et al., 2014). **Status:** partial research advance; source-reviewed Lean draft, uncompiled.

[Manuscript PDF](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Lean proof](lean/ThresholdCalibration/Main.lean) · [Exact calculator](checks/calibrate.py) · [Palomar metadata](lean/palomar/ThresholdCalibration/formalization.yaml)

## Result

The source removes nontrivial splits below `c/100` times the **mean reconstructed pendant weight** `m`. This is not a raw quartet-frequency cutoff. On four taxa the three QuartetSuite variants use the same filter, and we derive its actual denominator from site-pattern events.

For a target true quartet with weight `T`, maximum false weight `F`, and `m > 0`, the complete successful percentage interval is

`100 F / m < c ≤ 100 T / m`.

For JC69 with arbitrary pendant fidelities `a,b,c,d ∈ [0,1)` and internal fidelity `t ∈ [0,1)`, define

`A = ab + cd + 2abcd`, `B = ac + bd + 2abcd`, `C = ad + bc + 2abcd`.

A cutoff exists exactly when `t max(B,C) < A`. The proof starts from the full four-state ancestral-state sum. All quartet weights, triplet weights, and the pendant normalization are computed explicitly. Fidelity is conventionally `exp(-4 μℓ/3)`; the exponential CTMC construction is cited background.

If `T`, `F`, and `m` can each move independently by at most `δ`, every robust percentage lies in

`100(F+δ)/(m−δ) < c ≤ 100(T−δ)/(m+δ)`.

The single choice `c* = 50(T+F)/m` works for every `δ < ρ`, where

`ρ = m(T−F)/(2m+T+F)`.

No common cutoff works for `δ ≥ ρ`. This is sharp for the independent score box; realizable stochastic-law perturbations form a smaller set, so no sharp statistical minimax assertion is made.

## Scope and novelty

This is a complete local cutoff analysis with arbitrary branch lengths, not a complete answer for general networks. The remaining tasks are the recursive reconstruction on more than four taxa, identifying the target topology, general reticulation/ILS observation models, and statistical error bounds under dependence. The calculator is conditional on the target `12|34` and does not certify its biological correctness.

Long-branch attraction and quartet pattern probabilities are established background: [Felsenstein 1978](https://doi.org/10.1093/sysbio/27.4.401) and [Su–Townsend 2015](https://doi.org/10.1186/s12862-015-0364-7) are credited. The draft contribution is the literal [Yang et al. filter](https://doi.org/10.1186/1752-0509-8-21), its denominator and all cutoff boundaries, plus optimal deterministic calibration. Publication priority and specialist review remain pending; a search not finding a duplicate is not a proof of novelty.

## Exact examples

| JC fidelities `(a,b,c,d,t)` | Successful percentages | Interpretation |
| --- | --- | --- |
| `(0.1,0.9,0.1,0.9,0.9)` | None: lower endpoint ≈103.3302, upper endpoint ≈14.3784 | No threshold repairs the wrong pattern ordering. |
| `(0.1,0.1,0.1,0.1,0.5)` | `(33.2133…,34.5601…]` | Correct ordering, but `c=10` retains both false splits. |

These are exact-rational computations from the full site law, not simulations.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/calibrate.py --fidelities 0.1 0.1 0.1 0.1 0.5
python3 checks/calibrate.py --fidelities 0.1 0.9 0.1 0.9 0.9
python3 lean/scripts/sync_palomar.py --check
```

`--counts counts.json` accepts a JSON mapping from four-digit patterns over `0,1,2,3` to nonnegative integer counts. `--mixture classes.json` accepts objects with `weight` and five `fidelities`, with exact weights summing to one. The program pools residual-event probabilities **before** taking pendant minima. `--error-delta` supplies a deterministic bound, not an automatic confidence level.

The checker independently sums over 256 observed patterns and 16 ancestral-state pairs for 48 exact models, then compares all quartet formulas and pendant minima, all successful interval endpoints, error-box corners, and one mixture. It passed with 42 feasible and 6 infeasible models. [Receipt](checks/verification.json).

## Paper–Lean correspondence

| Paper | Lean declarations |
| --- | --- |
| Proposition 2.1, residual events | `source_residual`, `residual_nonneg`, `pendant_nonneg`, `residual_pos`, `pendant_pos`, `mean_pos` |
| Theorem 2.2, all population cutoffs | `cutoff_interval`, `cutoff_exists` |
| Proposition 3.1, actual JC site law and scores | `jc_quartets`, `jc_triplet`, `jc_pendant`, `kernel_pos`, `jc_positive` |
| Theorem 3.2, complete JC boundary | `jc_gaps`, `jc_feasibility`, `jc_filter_exists`, `jc_boundary_ratio` |
| Theorem 4.1, error-box corners and intervals | `robust_corners`, `robust_interval` |
| Theorem 4.2, optimal supremal error radius | `midpoint_gaps`, `optimal_radius`, `midpoint_robust` |

The definitions use an actual finite site law and the source's actual normalization. The proof library and Solution have no admissions or added axioms. The independent Challenge intentionally contains theorem holes. Definitions and 15 submitted target signatures match exactly in static checks.

**Lean compilation, kernel verification, executed axiom audits, Comparator and NanoDa have not been run.** This is a reviewed draft, not a machine-verified proof. The Python calculator is not extracted verified code. The exponential interpretation of the fidelities is background rather than a formal CTMC construction.

## Palomar package

The project root is `lean/`. It contains pinned dependencies, independent Challenge definitions, a matching Solution, `comparator.json`, `formalization.yaml`, and `scripts/Audit.lean`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ThresholdCalibration/comparator.json
```

The package is prepared for submission; it has not been submitted to or accepted by Palomar. [`submission.zip`](submission.zip) contains the paper, proof project, checks, license and manifest. [`checks/package.py`](checks/package.py) regenerates the archive after any edits.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT developed the mathematical draft, formal proof sources and computations. No independent human review is claimed. Apache-2.0; see [LICENSE](LICENSE).
