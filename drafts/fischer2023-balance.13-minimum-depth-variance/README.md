# Counting trees of minimum leaf-depth variance

Fischer 2023, question 13. The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give whole-interval formulas selecting all minimizing depth profiles and counts for the unlabelled unordered binary shapes with each profile. At 184 leaves exactly 26,463 shapes achieve the minimum. At each fixed deficit below a power of two the count eventually becomes a polynomial in the height parameter.

Arbitrary-degree minimizers are the series-reduced balanced trees already enumerated by Adams-Watters. The [source and conjecture audit](docs/CREDITS.md) distinguishes prior work and the November 2026 preprint from the draft's contributions. [Exact verification program](checks/extrema.py) · [Checks and remaining Lean proofs](docs/REPORT.md)
