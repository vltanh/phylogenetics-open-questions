# Exact counting of one-component normal networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research context](RESEARCH.md) · [Lean targets](lean/palomar/OneComponentNormal/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

[Cardona and Zhang](https://doi.org/10.1016/j.jcss.2020.06.001) ask for the number of rooted, taxon-preserving isomorphism classes of binary one-component normal networks with $n$ taxa and $k$ reticulations. The answer is $N(n,k)=\binom nk B(n-k,k)$. Choose the taxa below reticulations, then count the possible placements of their parents by a [paired-mark recurrence](docs/recurrence-notes.md).

The [array program](lean/OneComponentNormal/TableDefs.lean) computes the answer using only the number of ordinary leaves and the number of paired labels as indices. The [correctness theorem](lean/OneComponentNormal/Table.lean) equates the output with the cardinality of the [network isomorphism quotient](lean/OneComponentNormal/GraphDefs.lean). For $n\ge 2$ the maximum reticulation count is $n-2$, with $\binom n2 ((n-2)!)^2$ networks. The [adjacent row](lean/OneComponentNormal/Boundary.lean) at $k=n-3$ has a single-sum formula.

## Examples

Run `python3 -B checks/verify.py --count 20 5` for an exact evaluation, or `(cd lean && lake build && lake env lean --run scripts/RunScalar.lean)` for the Lean examples.

| Taxa | Reticulations | Networks |
| ---: | ---: | ---: |
| 4 | 1 | 48 |
| 5 | 2 | 1,140 |
| 6 | 3 | 39,600 |
| 8 | 4 | 208,787,040 |
| 8 | 6 | 14,515,200 |
| 20 | 5 | 18,003,031,425,872,361,270,867,104,640,000 |

The draft is AI reviewed and Lean verified within the [formalization map](docs/FORMALIZATION.md). The isomorphism proof uses adjacency multisets and arbitrary active vertex names. The stem arc and each reticulation's unique leaf arc are fixed by the encoding. The machine checks cover the number of summands in the table. Probability models, Python execution and machine costs remain outside Lean.
