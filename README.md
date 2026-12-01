# Fast split-toll moments and the two limits of stairs2

Fischer 2023, question 56, asks for the expected value and variance of the mean smaller-to-larger daughter leaf-count ratio. The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give exact moments, two explicit asymptotic means, positive Gaussian limits, and a coefficient algorithm for the larger class of symmetric split tolls separable on ordered daughter sizes.

The [exact arithmetic implementation](checks/moments.py) supports both models and a list of separable terms. Run `python3 checks/moments.py` for the finite verification. [Literature and credits](docs/CREDITS.md) · [Verification and Lean status](docs/REPORT.md)
