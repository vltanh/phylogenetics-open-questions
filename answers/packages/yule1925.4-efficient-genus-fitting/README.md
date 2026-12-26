# Claimed · An efficient fit for Yule's finite-age genus-size distribution

**Question** `yule1925.4`. Yule fitted the age of a group and its specific-to-generic mutation-rate ratio from the proportion of single-species genera and the mean genus size. He asked for a fitting procedure that would reduce the high sampling errors of those two estimates. [Yule, Section IV, pp. 51–64](https://doi.org/10.1098/rstb.1925.0002)

Starting at the unique interior moment fit, one full-histogram score update attains the inverse Fisher information under independent sampling from Yule's finite-age genus law. The limiting covariance improves strictly in every nonzero direction for every positive finite age and rate ratio. The proof distinguishes the two parameter directions using the first and third inverse-size coefficients in the tail of the log likelihood. The manuscript also gives the exact feasible range of the two starting summaries and an interval for bisection.

At the parameter pairs and sample sizes of Yule's four original fits, the model-based first-order age standard errors fall by 31–40% and the ratio standard errors by 29–38%. The manuscript gives both pairs of fits from the original appendix histograms. The Cerambycinae appendix counts sum to 5,719 species, one above the 5,718 in Table IV. The analysis uses the appendix counts as printed. [Manuscript PDF](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Source and formalization audit](docs/REPORT.md)

## Reproduce the application

Run these commands from this directory with Python 3.9 or later.

```sh
python3 checks/fit.py
python3 checks/verify.py
```

The first command recomputes both manuscript tables. The second checks histogram totals, unit mass, mean scores, model means, finite-difference derivatives, covariance ordering, quadrature stability and fallback behavior. Generic scoring and one-step estimation are classical. The specific result is the strict efficiency comparison for Yule's sampling model. The analysis assumes independent sampled genus sizes under a homogeneous model.

## Formalization

All 18 original targets compile on the original Lean 4.37.0-rc1 and Mathlib pins. The whole-library audit checks 880 declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. Both actual Comparator kernels, NanoDa and Lean default, accept the complete solution. The proofs retain the original probability law, empirical starting rule and exponential update; no model or asymptotic conclusion is assumed. [Verification receipts](checks/kernel-verification.json) · [Statement fidelity](checks/target-fidelity.json) · [Palomar metadata](lean/palomar/YuleFit/formalization.yaml)

The formal targets include exact moment feasibility and uniqueness, strict covariance order, the actual estimator’s asymptotic expansion, and its Gaussian characteristic-function limit. Numerical quadrature, the manuscript’s standalone interpretation of the moment fit’s asymptotic covariance, and deriving an iid sampling experiment from a separately conditioned branching process remain outside those 18 targets. The complete theoretical answer is **Claimed**: no complete matching literature answer has been verified. [Scope and source review](docs/REPORT.md)

From `lean`, reproduce the proof checks with:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/YuleFit/comparator.json
```

The standalone source ref is `packages/yule1925.4`. The Lean project root is `lean`, and the registry input paths are `palomar/YuleFit/comparator.json` and `palomar/YuleFit/formalization.yaml`.
