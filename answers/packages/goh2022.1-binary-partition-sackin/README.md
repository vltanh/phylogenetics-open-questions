# A binary-partition formula for the total Sackin index of unordered tree shapes

**Claimed for goh2022.1.** Theorem 1 gives the exact sum of all leaf depths over unlabelled, non-plane, full binary rooted trees on each positive number of leaves. Every summand is a product of rational numbers indexed by the multiplicities of powers of two. Theorem 3 gives the entire aggregate leaf-depth profile. The sum uses only the input leaf count and, for the profile, the depth.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Question, prior results and formalization gaps](docs/REPORT.md)
- [Lean targets](lean/SackinShapes/Results.lean) and [Palomar metadata](lean/palomar/SackinShapes/formalization.yaml)
- [Attribution](docs/CREDITS.md)

Run `python3 checks/verify.py` from this directory. It compares totals for 1–50 leaves with the published recurrences and compares every depth through the leaf count with direct unordered-shape enumeration for 1–11 leaves. The three-page PDF was built with Tectonic. The Lean draft has four implementation proof holes. Compilation, the axiom audit and Comparator are deferred.

[Standalone Palomar source at its immutable revision](https://github.com/vltanh/phylogenetics-open-questions/tree/d76bccaf70c998366c75951235857eeb2ab76aa3)
