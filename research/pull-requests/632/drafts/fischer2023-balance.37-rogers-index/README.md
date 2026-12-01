# Rogers’ J and stairs1

Fischer 2023, question 37, also resolves question 54 through the identity stairs1 = J/(n−1). The standalone package contains [the paper](docs/paper.pdf), its [TeX source](docs/paper.tex), [literature attribution](docs/CREDITS.md), [exact rational implementation](checks/moments.py) and [verification report](docs/REPORT.md).

Rogers’ recursions apply to both models. The present coefficient formulas compute every finite mean and variance through N by a constant number of polynomial multiplications. The two Gaussian limits have respective mean slopes 2−2 log 2 and 2−4/π. Run `python3 checks/moments.py` to reproduce the finite checks.
