# Extremal level-width increases in rooted tree shapes

The paper gives the largest signed increase between consecutive levels for each binary leaf count and describes every maximizing shape. A cycle-index sum counts the arbitrary-degree nonunary minimizers. The width profile also gives a two-coordinate recursive statistic.

## Evaluate the extrema

    python3 checks/extrema.py 10

For ten leaves the binary maximum is four, and 92 arbitrary-degree shapes attain the minimum of one.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the prime-exponent recursion, the binary ancestor and leaf-count bounds, the necessary threshold, and the minimum of one. It also proves that relabelling the parent maps preserves the leaf count and the exclusion of unary vertices. The manuscript gives the realizing construction, characterization of all maximizers and full cycle-index count.

    cd lean
    lake build

[Profile encoding](lean/WidthExtrema/Main.lean) · [Binary threshold](lean/WidthExtrema/Threshold.lean) · [Parent maps](lean/WidthExtrema/Relabelling.lean) · [Palomar metadata](lean/palomar/WidthExtrema/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
