# The phylogenetic ŝ-shape statistic as a binary-search-tree functional

Deleting external leaves leaves (k-1) internal keys in every (k)-leaf subtree. The package proves the corresponding log-size identity, the full finite mean and variance in the Yule and uniform labelled models, and the optimality of the equal-prior shape test.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean proofs](lean/SShape/Main.lean) and [Palomar metadata](lean/palomar/SShape/formalization.yaml)

Run `cd lean && lake build` to build the proofs and challenge. The manuscript proves the cherry enumeration and exponential tail estimates and derives the limiting laws from the cited results.
