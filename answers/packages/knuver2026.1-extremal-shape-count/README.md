# Direct counts for Colless–Sackin extremal tree shapes

This package addresses `knuver2026.1`. A finite constant-term product and an equivalent multinomial sum count the unordered, unlabelled rooted binary tree shapes minimizing Colless minus Sackin for any $n\ge1$. The factors are explicit in $n$ and binary digit sums. [Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md)

For each fixed $t\ge1$, the counts at $2^k+t$ and $2^k-t$ eventually agree with polynomials in $k$ of degrees $2t-1$ and $t-1$, respectively. The manuscript gives explicit starting exponents. Polynomial evaluation takes $O(t)$ arithmetic operations once the coefficients are available, and the necessary seed counts use $O(t)$ leaves.

## Reproduce the exact checks

```sh
python checks/verify.py
python checks/count.py direct 18
python checks/count.py dyadic 1 2 1000000
```

Python 3.10 or later is sufficient. The verifier compares direct counts with the published recurrence and independent shape enumeration. It also checks the root partitions and the integer-polynomial evaluations.

## Lean and Palomar

Lean verifies the shape encoding, the score identity, the equal-child weight, and finite score, count and split comparisons. The manuscript proves the general enumeration formula and the dyadic degrees. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`.

[Standalone source archive](submission/palomar-submission.tar.gz) · [Archive checksum](submission/SHA256SUMS) · [Toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json) · [Palomar metadata](lean/palomar/ExtremalCount/formalization.yaml)

Linda Knüver and Mareike Fischer posed the question.
