# Maximum width divided by height in two tree models

For trees with at least two leaves, the package computes the exact joint distribution of maximum all-vertex width and edge height under uniform labelled and Yule sampling. The joint distribution gives the mean and variance of their ratio.

The manuscript derives a nonconstant Brownian-excursion limit for uniform sampling, including convergence of positive moments. For Yule sampling it gives the first two orders of the mean and an upper bound on the variance.

## Evaluate the moments

```sh
python3 checks/ratio.py 4 uniform
python3 checks/ratio.py 4 yule
```

For four leaves the uniform mean and variance are `14/15` and `64/225`. The Yule values are `10/9` and `32/81`.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the finite ratio moments from the joint cumulative counts, both transfer computations at four leaves, and deterministic inequalities used in the limiting arguments. The manuscript establishes the general transfer equalities and derives the asymptotic results from the cited probability laws.

```sh
cd lean
lake build
```

[Finite moments](lean/WidthHeight/Main.lean) · [Width and height bounds](lean/WidthHeight/TreeBounds.lean) · [Palomar metadata](lean/palomar/WidthHeight/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
