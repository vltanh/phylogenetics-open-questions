# Finite Colless-like moments and a uniform variance bound

For binary phylogenetic trees under Yule or uniform labelled sampling (PDA), the paper gives finite clade sums for the mean and variance of every Colless-like index. If $L$ is the four-tip caterpillar score, the variance is at least $nL^2/45$ under Yule and $nL^2/80$ under PDA for every $n ≥ 4$. The algorithm uses exactly floor((N−1)²/4) dissimilarity queries for both models through size $N$. A deterministic oracle algorithm needs all those queries in the worst case to compute even one final mean.

## Compute the moments

    cd checks
    python3 -c 'from moments import simultaneous; print({m: (x[0][4],x[1][4]) for m,x in simultaneous(("Yule","PDA"),4,lambda i,j: 1).items()})'

With a constant positive toll on unequal sizes, the four-leaf means and variances are $(4/3, 8/9)$ under Yule and $(8/5, 16/25)$ under PDA.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean, NanoDa and verified Con-Ron accepted all 11 original targets. The proof library derives both split laws, both closed clade counts, the exact moment recurrences, the variance bounds and the necessary and sufficient set of query addresses.

    cd lean
    lake build

[Palomar metadata](lean/palomar/CollessMoments/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
