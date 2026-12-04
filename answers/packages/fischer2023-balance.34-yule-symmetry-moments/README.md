# Exact symmetry-node moments for Yule trees

The symmetry nodes index counts internal vertices whose two child shapes differ. This package gives the exact mean and variance under the Yule model for every positive leaf count. A recurrence for powers of ranked-history counts computes all sizes through (N) in (O(N^2)) integer arithmetic operations at fixed moment order.

The mean index grows at a rate between 0.6204354 and 0.6204507 per leaf. The limiting variance per leaf is at least (68/945). A threshold at two thirds of the leaf count distinguishes Yule from uniform leaf-labelled trees with error of order (1/n) under either model.

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

## Evaluate the moments

```sh
python3 checks/yule.py 4
```

This prints the exact mean (4/3) and variance (8/9).

## Lean

Lean verifies the unordered tree codes, the factorial count of literal histories, exact moments from grouped history masses, the fuelled evaluator under the recurrence, the weighted visit bound and the local symmetry identity used for protected fringes. The manuscript proves the history recurrence, asymptotic slope, variance bound and classification result.

```sh
cd lean
lake build
```

[History model](lean/YuleSymmetry/Histories.lean) · [Finite moments](lean/YuleSymmetry/Moments.lean) · [Palomar metadata](lean/palomar/YuleSymmetry/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, evaluator and Lean formalization. [Apache-2.0](LICENSE)
