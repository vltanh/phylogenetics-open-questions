# Exact moments of mean and total Fusco–Cronk scores

This package answers fischer2023-balance.33. It computes all first and second moments for the mean, total and root indices in the Yule and uniform models. At five leaves, the mean corrected score under Yule is 3/8 and the uncorrected mean is 5/12. This corrects two statements of Fischer et al., Proposition 17.10. The corrected Yule mean approaches 1/2 asymptotically.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Checks, attributions, limitations](docs/REPORT.md)
- [Exact tables](checks/moments.py) and [verification](checks/verify.py)
- [Lean draft](lean/IMoments/Main.lean) and [Palomar metadata](lean/palomar/IMoments/formalization.yaml)

Run `python3 checks/verify.py`. Compilation is deferred and all ten implementation proof targets contain holes.
