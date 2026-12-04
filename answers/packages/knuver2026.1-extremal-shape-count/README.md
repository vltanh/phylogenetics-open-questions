# Direct counts for Colless–Sackin extremal tree shapes

This draft answers `knuver2026.1`. A finite constant-term product and an equivalent multinomial sum count the unordered, unlabelled rooted binary tree shapes minimizing Colless minus Sackin for any $n\ge1$. The factors are explicit in $n$ and binary digit sums. [Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md)

For each fixed $t\ge1$, the counts at $2^k+t$ and $2^k-t$ eventually agree with polynomials in $k$ of degrees $2t-1$ and $t-1$, respectively. The manuscript gives explicit starting exponents. Polynomial evaluation takes $O(t)$ arithmetic operations once the coefficients are available, and the necessary seed counts use $O(t)$ leaves.

## Reproduce the exact checks

```sh
python checks/verify.py
python checks/count.py direct 18
python checks/count.py dyadic 1 2 1000000
```

Python 3.10 or later is sufficient. The direct call gives 13. The second uses the polynomial for $a(2^k+2)$ at $k=10^6$. The verification covers 62 direct-formula inputs, 44,398 tree shapes, 511 split-set comparisons against the paper's Colless/echelon characterization, 321 dyadic cases and four evaluations at exponent $10^6$.

## Lean and Palomar

The draft models unordered shapes by sorting child encodings. Seven theorem targets have explicit unfinished proofs for the score identity, maximal binary-digit score, finite multinomial count, two root-split descriptions and two polynomial-degree theorems. The equivalent constant-term notation and computational evaluation are documented in the manuscript and Python. Lean elaboration, compilation and the Comparator are deferred.

[Standalone source archive](submission/palomar-submission.tar.gz) · [Archive checksum](submission/SHA256SUMS) · [Toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json) · [Palomar metadata](lean/palomar/ExtremalCount/formalization.yaml)

Linda Knüver and Mareike Fischer posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the literature audit, derivations, manuscript, verification code and Lean drafting.
