# Sharp guarantees and approximation algorithms for maximum binet compatibility

[Question vaniersel2017.4](https://doi.org/10.1007/s11538-017-0275-4) asks about thin inputs and approximation of the optimum. The [draft](docs/paper.pdf) gives a finite bound on the guaranteed fraction, a deterministic algorithm for arbitrary sets of binary level-1 binets and an approximation scheme for dense sets.

## Input fraction and approximation ratio

Let `n` be the taxon count, `m` the input size, and `OPT` the largest compatible subset size. The displaying binary network may have arbitrary level. A thin input asks for at most one binet per pair. A complete thin input asks for exactly one on every pair.

- For complete thin inputs with `n ≥ 2`, the minimum of `OPT / m` lies between `1/3 + 2/(75√n)` and `1/3 + 80/√n`. Thinness cannot improve the uniform constant.
- For `n ≥ 1`, a deterministic polynomial-time algorithm achieves at least `(8√n + 1)/(24√n + 1)` times `OPT` on arbitrary sets. On thin sets it achieves that fraction of the input itself.
- For fixed `ρ > 0` and `ε > 0`, if `m ≥ ρ n(n−1)/2`, an efficient polynomial-time approximation scheme achieves at least `(1 − ε) OPT`. The exponent in the running time is independent of the accuracy.
- Under the Unique Games Conjecture, a fixed ratio better than one third is NP-hard on general thin inputs. The reduction uses [ordered phylogenetic constraint hardness](https://arxiv.org/abs/2212.12765v2) with ternary branching. This conclusion is conditional and permits sparse inputs.

The [finite certificates](checks/verification.json) use an exponential moment and a prefix code. The tighter asymptotic rate uses successive rank grids. The ordering algorithm exposes an imbalance by conditional expectations and compares the resulting orders with an all-tree plan. The dense search reuses an affine sample to estimate the interactions with unassigned taxa. The hardness reduction spreads weighted requests across pairs of copies using a finite field.

## Proofs and checks

The [Lean proof map](docs/FORMALIZATION.md) links each numbered claim in the [source manuscript](docs/paper.tex) to its proof and [Comparator target](docs/theorem-map.tsv). Lean proves the results for expressions and split plans, including the finite conversion of a payoff gap into a thin unweighted instance. The [scope report](docs/REPORT.md) distinguishes the formal theorems from the cited graph and complexity results.

The [verification guide](VERIFICATION.md) covers the local build, the axiom audit, Comparator, the [reference algorithms](checks/algorithms.py), the [executable checks](checks/verify.py) and the [source archive](palomar-source.zip).
