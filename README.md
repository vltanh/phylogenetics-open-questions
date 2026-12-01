# Furnas-rank moments

Fischer 2023, question 42. The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give finite mean and variance algorithms under both sampling laws and identify their distinct fractional-rank limits. The Yule deficit has a closed limiting CDF and logarithmically enhanced variance. The PDA limit is continuous, singular and has full support on the unit interval.

The [exact algorithm](checks/moments.py) stores rank distributions only through half the target leaf count. Run `python3 checks/moments.py` for the checks. [Sources and attribution](docs/CREDITS.md) · [Verification report](docs/REPORT.md)
