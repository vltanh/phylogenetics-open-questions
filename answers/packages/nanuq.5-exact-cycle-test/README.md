# An exact finite-count test for a quartet three-cycle

NANUQ uses gene quartet counts to distinguish star, tree and four-cycle patterns. A three-cycle with two leaves below its hybrid can have a non-tree-like distribution that also arises from a four-cycle. [Allman, Baños and Rhodes](https://doi.org/10.1186/s13015-019-0159-2) propose an additional test for this situation.

The [paper](docs/paper.pdf) gives an exact finite-count likelihood-ratio test for the truncated line segments of the three-cycle model. It calibrates the crossing and endpoints by maximizing a single Bernstein polynomial. A rational sign certificate can settle a level decision even when the maximum equals the level at an irrational parameter.

**Interpretation.** Rejection is evidence against the tree and three-cycle probability models at the selected level. In the binary level-one model this gives evidence for a four-cycle. Retaining the null leaves genuine ambiguity. It cannot identify the cycle type. Calibration assumes independent, correctly resolved counts at the chosen quartet. Familywise screening permits dependence between quartets.

## Optional NANUQ screen

With [MSCquartets 3.3](https://cran.r-project.org/package=MSCquartets) and Python 3.10 or later, run from this package root.

```r
source("NANUQ32.R")
counts <- matrix(c(1, 1, 1, 1, 60, 60, 30), nrow = 1)
colnames(counts) <- c("A", "B", "C", "D", "12|34", "13|24", "14|23")
fit <- NANUQ32(counts, level32 = "1/20")
stopifnot(fit$screen32$call == "ambiguous")
```

[NANUQ32.R](NANUQ32.R) calls `MSCquartets::NANUQ`. It takes resolved count or p-value matrices in NANUQ format, or gene tree input accepted by that function. For trees the wrapper uses `omit=TRUE`. For a matrix supply integer counts of resolved quartets, without redistributing unresolved mass. The count law must hold for the retained loci. Use `test32=FALSE` for the ordinary result. The wrapper is distributed here separately from MSCquartets.

* `pTable` contains the ordinary p-values. `baseline` is the ordinary distance matrix.
* `screen32` gives each row's level, rational lower and upper endpoints, decision and screened call. An ordinary four-cycle candidate remains a four-cycle call only if the additional test rejects. The screen flags every other such candidate as ambiguous.
* `dist` uses NANUQ's unresolved contribution on ambiguous rows. The wrapper routes those rows through the star branch in a separate copy used only to compute distances. This convention makes no star inference. Recomputing distances inherits NANUQ's random tie breaking on other rows.
* The default divides `level32` by the full prespecified table size. Use `family=FALSE` for individual levels. Supply the level as a rational string, and set `engine` to the path of [nanuq32.py](nanuq32.py) if working outside the package root.

### Sensitivity to errors

Set `errors` to a prespecified nonnegative integer bound on mistaken resolutions per row. The default is zero. The screen uses the largest calibrated p-value over all corrections within the bound, including the uncorrected row. It requires the latent counts to have the multinomial law. If the budgets simultaneously hold except with probability at most η, add η to the family false-call bound. The wrapper does not estimate this probability.

## Standalone test

```sh
python3 -B cycle_test.py 40 40 0 --alpha 1/20
```

Use `--errors 1` to allow a single wrong resolution, or pass `errors=1` to `FixedSize.calibrate`. At level `11/50`, the row `(10,9,1)` rejects without errors and retains with this budget. The least favorable row is `(9,9,2)`.

The default floor is `1/6`. Use `--floor 0` for the cut model or `--floor 1/3` for the tree model. For a fixed subdivision budget, `--bounded` disables the [sign certificate](certificate.py) fallback. The budget limits interval splits. An undecided bracket never causes rejection. The R equivalent is `exact=FALSE`.

```python
from fractions import Fraction
from cycle_test import FixedSize

fit = FixedSize(20)
level = Fraction(11, 50)
result = fit.calibrate((10, 9, 1), alpha=level, budget=0, exact=True)
assert result.decision(level) == "reject"
assert result.proof.check(fit.coefficients((10, 9, 1)), fit.floor, level) == "reject"
```

The [implementation](cycle_test.py) caches count powers and binomial prefix sums. Large sample sizes can require substantial memory and large integers, especially for exact decisions at a tight threshold.

## Proofs and checks

[TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Theorem table](docs/theorem-map.tsv) · [Scope](docs/REPORT.md) · [Lean](LEAN.md) · [Verification guide](docs/VERIFICATION.md) · [Credits](docs/CREDITS.md)

```sh
python3 -B checks/verify.py
python3 -B checks/decisions.py
python3 -B checks/budget.py
Rscript --vanilla checks/nanuq.R
python3 -B checks/catalogue.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
python3 -B checks/package.py
```

The [source archive](palomar-source.zip) includes the [Comparator configuration](lean/palomar/ExactCycleTest/comparator.json) and [formalization metadata](lean/palomar/ExactCycleTest/formalization.yaml). The [verification guide](docs/VERIFICATION.md) lists dependencies and the alternative CRAN release replay.
