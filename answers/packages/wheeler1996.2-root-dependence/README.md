# Root dependence with unique tracebacks in optimization alignment

Under the unit-cost down-pass for `wheeler1996.2`, the synthetic words `GAACC`, `GCCCCGGA`, and `CGACAAA` give rooted scores of 9, 8, and 8. Each merge at every root has a unique optimum traceback. For the smaller witness `A`, `ACC`, and `GGA`, retaining every local ancestral word gives scores of 5, 4, and 4. The root with score 5 needs a strictly suboptimal first-merge word to reach the global score 4.

For a three-leaf tree, the best score over all optimal traces is the first pair’s distance plus the third word’s distance to that pair’s metric interval. A cubic prefix dynamic program computes this score. For equal-length input, the strict gap-cost bound forces Fitch parsimony on the input coordinates, which gives a root-invariant score.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources](docs/sources.md) and [credits](docs/CREDITS.md)
- [Exact checker](checks/verify.py)
- [Lean statements and verification](LEAN.md)
- [Standalone Lean archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run `python checks/verify.py` with Python 3.10 or newer to check the witnesses, profile expansions, metric intervals, three-leaf root scores, and the strict gap-cost bound on finite fixtures.
