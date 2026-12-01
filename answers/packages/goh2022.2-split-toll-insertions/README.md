# Extending the uniform edge insertion calculation to split statistics

**Claimed for goh2022.2.** Theorem 1 applies Goh, Fuchs and Zhang’s insertion method to every rational-valued symmetric split score. Theorem 2 gives an exact conditional mean for each polynomial score after any number of insertions from any starting tree. Corollary 3 computes the quadratic and quartic imbalance means. The known unconditional quadratic value is credited to Bartoszek et al.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Sources, catalogue search and Lean gaps](docs/REPORT.md)
- [Lean targets](lean/SplitTolls/Results.lean) and [Palomar metadata](lean/palomar/SplitTolls/formalization.yaml)
- [Contributor roles and checks](docs/CREDITS.md)

Run `python3 checks/verify.py` from this directory. Lean compilation, the axiom audit and Comparator were deferred. Five implementation proofs remain unfinished.

[Standalone Palomar source at its immutable revision](https://github.com/vltanh/phylogenetics-open-questions/tree/eb2383d1ea30ed9424c20a55040030ad06d85fe2)
