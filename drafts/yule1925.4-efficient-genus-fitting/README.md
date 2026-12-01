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

The uncompiled Lean draft contains 18 aligned targets and nine direct implementation proof holes. The target list includes the exact feasibility range, strict covariance difference, asymptotic linear expansion, and a normal limit expressed by characteristic functions under the product likelihood. The mathematical proofs are in the manuscript. The package contains the Challenge, Solution, comparator configuration, strict axiom audit, metadata and root license. Kernel checks and registry preflight remain pending. [Draft status](docs/REPORT.md) · [Palomar metadata](lean/palomar/YuleFit/formalization.yaml)

The standalone source ref is `packages/yule1925.4`. The Lean project root is `lean`, and the registry input paths are `palomar/YuleFit/comparator.json` and `palomar/YuleFit/formalization.yaml`.
