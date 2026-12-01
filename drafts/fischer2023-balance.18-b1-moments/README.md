# Exact moments of the B₁ tree balance index

**Claimed** for `fischer2023-balance.18`. Fischer et al. list the Yule and uniform means and variances as open on p. 109 of their 2023 survey. The algorithm computes all four values exactly. It conditions on subtree height so it can retain the dependence between each length reciprocal and its child scores. The reference implementation uses polynomial time and linear working space in the arithmetic model. [Survey chapter](https://doi.org/10.1007/978-3-031-39800-1_10) · [Authors’ fact sheet](https://treebalance.wordpress.com/b%E2%82%81-index/)

The mean per leaf lies in disjoint limiting intervals under the two laws. Positive linear variance and a Gaussian limit hold in both. The proof uses published limit theorems for additive tree functionals, with a width estimate for uniform trees and a same-height replacement to obtain explicit positive variance bounds. A single threshold distinguishes the models consistently. [Paper](docs/paper.pdf) · [Source](docs/paper.tex)

Run `python checks/moments.py yule 30` or use `pda` for the uniform law. Run `python checks/verify.py` for an independent enumeration through ten leaves and exact slope certificates at cutoff 50. [Exact algorithm](checks/moments.py) · [Independent checks](checks/verify.py)

The Palomar source package has 21 uncompiled Lean targets and 11 direct implementation proof holes. No kernel or Comparator result is claimed. [Formalization report](docs/REPORT.md) · [Challenge and Solution](lean/palomar/BOne) · [Standalone package branch](https://github.com/vltanh/phylogenetics-open-questions/tree/packages/fischer2023-balance.18)
