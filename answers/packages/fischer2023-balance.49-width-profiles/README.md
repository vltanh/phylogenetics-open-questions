# Exact width distributions for uniform and Yule phylogenetic trees

This package computes the exact distribution, mean and variance of the maximum number of vertices at a level of a full binary tree. The uniform model uses a recurrence on available positions and remaining forks. The Yule model uses the leaf counts of the subtrees on successive levels.

## Evaluate the moments

```sh
python3 checks/width.py 4 uniform
python3 checks/width.py 4 yule
```

The uniform mean and variance are `12/5` and `16/25`. The Yule values are `8/3` and `8/9`.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the exact width identity, the adjacent cumulative counts and moment formulas, the one-leaf and four-leaf laws, and both transfers at four leaves. The general transfer equalities and the uniform and Yule asymptotic arguments are given in the manuscript. The Lean asymptotic implication takes the internal width limit as a premise.

```sh
cd lean
lake build
```

[Lean results](lean/WidthProfiles/Results.lean) · [Palomar metadata](lean/palomar/WidthProfiles/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
