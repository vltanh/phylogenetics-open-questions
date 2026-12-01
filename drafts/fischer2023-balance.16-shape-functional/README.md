# The phylogenetic ŝ-shape statistic as a binary-search-tree functional

For fischer2023-balance.16, a k-leaf subtree has k−1 internal keys. This identifies the queried statistic with Fill’s binary-search-tree shape functional and transfers the uniform variance theorem of Fill and Kapur. The paper gives exact root-inclusive finite formulas, both model CLTs, and an exponentially small error bound for a test based on the statistic.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources, checks and limitations](docs/REPORT.md)
- [Executable finite checks](checks/verify.py)
- [Lean statements](lean/SShape/Main.lean) and [Palomar bundle](lean/palomar/SShape/formalization.yaml)

Run `python3 checks/verify.py`. Nine implementation proofs remain unrevised proof holes; compilation was deferred.
