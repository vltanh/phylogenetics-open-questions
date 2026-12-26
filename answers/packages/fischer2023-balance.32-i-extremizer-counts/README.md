# Counting extremizers of the Fusco–Cronk indices

Four restricted Euler transforms count minimum total imbalance and the two extremes of mean imbalance for unlabelled, nonunary rooted tree shapes. They cover the ordinary and corrected scores. The corrected mean has two maximizers at each of four and six leaves, with values 3/4 and 11/12.

## Compute counts

    PYTHONPATH=checks python3 -c 'from count import extremizers; print(extremizers(6)[-1])'

The six-leaf row is `(14, 4, 11, 2)`, giving the total minimum, mean minimum, ordinary mean maximum and corrected mean maximum counts.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the reductions from score extrema to the four constrained families, the exact small-size counts and exceptional values, and the divisor-recurrence uniqueness and cancellation identities. The manuscript derives the general Euler-transform identity for the counts of unordered shapes and gives the complexity bounds.

    cd lean
    lake build

[Extremizer counts](lean/IExtrema/Classify.lean) · [Small sizes](lean/IExtrema/Enumeration.lean) · [Recurrence](lean/IExtrema/Recurrence.lean) · [Palomar metadata](lean/palomar/IExtrema/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
