# The largest increase between successive widths

The package computes the exact distribution, mean and variance of the largest signed increase between successive levels of a rooted binary tree under uniform labelled and Yule sampling. It covers every leaf count of two or more. The manuscript also gives a consistent test that chooses Yule when the increase exceeds the square root of the leaf count.

## Evaluate the moments

    python3 checks/gain.py 4 uniform
    python3 checks/gain.py 4 yule

At four leaves the uniform mean and variance are 6/5 and 4/25. The Yule values are 4/3 and 2/9.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the signed statistic, its support, both normalizers, and the exact moment formulas from cumulative counts. It checks the uniform transfer at four leaves and the frontier cap rejection rule and verifies the deterministic bounds used in the asymptotic arguments. The manuscript proves the general transfer equalities and probability bounds.

    cd lean
    lake build

[Finite moments](lean/WidthIncrease/Main.lean) · [Breadth-first signs](lean/WidthIncrease/SignWord.lean) · [Palomar metadata](lean/palomar/WidthIncrease/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
