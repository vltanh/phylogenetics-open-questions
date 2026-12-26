# Exact blocks for gap-aware posterior multiple alignment

The signed match gains for AMAP and direct false-match loss yield an exact multirow optimization problem. Positive-gain components and row precedence identify the finest ordered blocks that retain every positive edge. Concatenating the optimal block alignments gives a global optimum under the supplied marginals. Pairwise increasing-chain maxima certify the score loss after thinning. The hardness transfer uses coherent posterior marginals on one-residue rows.

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean scope](LEAN.md) · [Standalone source](palomar-source.zip)

Run the exact rational reference and independent synthetic oracles from the package root.

```sh
python checks/verify.py
python checks/independent.py
```

Run `python checks/package.py --check` in the repository package to reproduce the archived bytes and check its SHA-256 digest.
