# Exact Colijn–Plazzotta moments

Fischer 2023 question 41 and Devroye et al. 2025 question 1 ask for the same exact mean and variance. The [paper](docs/paper.pdf) and [TeX](docs/paper.tex) give a finite calculation for both Yule and PDA sampling that enumerates actual shapes only through half the target leaf number. The paper also identifies the third-highest rank and gives the next terms beyond the published mean and variance equivalents.

The [integer implementation](checks/moments.py) supplies `collect(n, model)` for models `'Yule'` and `'PDA'`. Running the script directly verifies its results. [Sources](docs/CREDITS.md) · [Verification report](docs/REPORT.md)
