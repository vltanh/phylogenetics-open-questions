# Equal-weights Colless moments

Fischer 2023, question 27. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources and earlier answers](docs/CREDITS.md) · [Verification report](docs/REPORT.md)

Published split recursions give finite expectations and variances under both models. This draft proves nondegenerate Gaussian limits and a consistent one-half threshold test for distinguishing Yule and PDA sampling.

The standalone Lean project is in `lean`, with statements and definitions in `lean/I2Moments` and submission sources in `lean/palomar/I2Moments`. Run the finite independent checks with `python3 checks/moments.py`.
