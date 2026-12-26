# Literature · Cavender's Dollo-limit calibration

**The Poisson confidence level is exact if and only if the parsimony threshold is at least one third of the observable character count.** Write `M` for the positive number of observed nonconstant characters and `r` for the nonnegative integer cutoff. Cavender rejects for a count strictly greater than `r`. The infimum confidence level equals the Poisson CDF at `r` exactly when `3r ≥ M`. Taking its complement gives the test size. Anderson and Samuels’ 1967 fixed-mean binomial CDF comparisons already imply this answer for Cavender's displayed equation (5). [Cavender, pp. 225–226](https://doi.org/10.1016/0025-5564(81)90087-0) · [Anderson and Samuels, Theorems 2.1 and 2.3](https://digicoll.lib.berkeley.edu/record/112999/files/math_s5_v1_article-01.pdf)

Below the threshold a single binomial CDF gives the confidence level. The printed infimum over all integer totals larger than `M` selects `M+1` trials. The original model restricts the equilibrium probability and estimates the total with a floor. It selects `ceil(4M/3)` trials. The manuscript proves that the additional partially available floor cell cannot lower this second value. Above or at the threshold the infimum is approached as the estimated total diverges. The leading approximation error has order `1/n` off the mean and order `1/n²` at the integer mean. [Manuscript PDF](docs/paper.pdf) · [LaTeX](docs/paper.tex)

For Cavender's own example, `M=10, r=3`, the printed confidence is 0.5606687207, the floor-model confidence is 0.5635495459 and the Poisson value is 0.5729859919. The package evaluates the finite binomial answer exactly and returns rational enclosures for the Poisson answer. It follows the source's estimated-total calibration.

## Reproduction and package

```sh
python3 checks/calibrate.py
python3 checks/verify.py
```

The exact checks compare adjacent fixed-mean CDFs, truncated-cell endpoints, interior cell values, and convergence coefficients using rational arithmetic.

Lean proves the exact confidence levels and cutoff for both domains. The convergence rates are proved in the manuscript. From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=palomar/Dollo/comparator.json`. [Source and proof scope](docs/REPORT.md) · [Formalization metadata](lean/palomar/Dollo/formalization.yaml)
