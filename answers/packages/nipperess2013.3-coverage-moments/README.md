# Rarefied phylogenetic diversity at equal estimated sample coverage

The conditional mean and variance of rooted or unrooted phylogenetic diversity are computable for uniform subsamples of a fixed marked tree. The method pairs each depth with estimated expected coverage and supplies a randomized interpolation when adjacent depths have distinct coverage coordinates.

- [Mathematical statement and proof](docs/paper.md)
- [Exact reference implementation](checks/coverage.py)
- [Independent path and held-out enumeration](checks/verify.py)
- [Lean statements, proofs and reproducibility scope](lean/palomar/PDCoverage/formalization.yaml)

Run `python checks/verify.py` for the finite checks. Run `lake build` from `lean/` for the library and the Palomar interfaces. `submission.sha256` identifies the standalone archive.
