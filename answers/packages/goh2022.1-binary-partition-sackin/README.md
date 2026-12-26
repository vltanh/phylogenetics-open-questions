# Binary-partition formulas for unordered Sackin totals

A finite sum of rational products gives the total Sackin index over all rooted unordered unlabelled full binary shapes with a given positive leaf count. A second formula counts leaf occurrences at each depth. The summation uses multiplicities of powers of two and depends only on the given leaf count and depth. [Manuscript](docs/paper.pdf)

Lean proves that the canonical tree enumeration is exact and that its depth profile has the correct mass and first moment. It verifies the algebraic recurrence for the exponents in the dyadic coefficient product. The generating-series expansion and closed formulas are proved in the manuscript. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python checks/verify.py` to compare the total with the published recurrence and the depth profile with direct enumeration.
