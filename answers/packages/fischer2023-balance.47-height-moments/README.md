# A finite determinant for phylogenetic tree height

Under Yule and uniform labelled sampling, one rational matrix indexed by integer partitions gives the probability generating polynomial of maximum leaf depth. Its adjugate gives exact nonrecursive formulas for the mean and variance. The calculator uses the classical cutoff polynomials for practical evaluation.

## Compute the four-leaf moments

    cd checks
    python3 -c 'from height import moments; print({m: tuple(row[3] for row in moments(m,4)) for m in ("Yule","PDA")})'

The four-leaf mean and variance are 8/3 and 2/9 under Yule, and 14/5 and 4/25 under PDA.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean, NanoDa and verified Con-Ron accepted all eight original finite targets. They cover the partition transition, the full height distribution, the bordered determinant, its finite moment formulas, both cutoff recurrences and the common Yule denominator. The manuscript derives the asymptotic conclusions from Flajolet–Odlyzko and Reed.

    cd lean
    lake build

[Palomar metadata](lean/palomar/HeightMoments/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
