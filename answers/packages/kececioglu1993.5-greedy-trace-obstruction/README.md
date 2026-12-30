# A quadratic approximation gap for the minimum-cut trace heuristic

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Checks](VERIFICATION.md) · [Source interpretation](SOURCE_NOTES.md)

**Partial for `kececioglu1993.5`.** The minimum-loss rule in Section 4.2 of [Kececioglu (1993)](https://doi.org/10.1007/BFb0029800) has no constant approximation factor on pairwise alignment graphs. The question allows other simple variants.

## Where the loss occurs

Give the singleton rows $X_0,\ldots,X_{n-1}$ clique edges of weight $n$. Match $X_i$ with $Y_{i\bmod 2}$ in a row $(Y_0,Y_1)$ at weight $3n+i+1$. As long as at least six singletons remain, either end uniquely favors taking the least remaining index alone. Its gain is zero. At five the minimum cut separates the parity classes and the last matches survive.

| Policy | Score | Range |
| --- | --- | --- |
| Minimum loss, even with a choice of end at every step | $24n-10$ | $n\ge5$ |
| Optimal continuation once nine singletons remain | $56n-20$ | $n\ge9$ |
| Best alignment, with $h=\lceil n/2\rceil$ | $n\binom n2+h(4n+1-h)$ | $n\ge7$ |

At $n=10$ these scores are $230$, $540$ and $630$. The optimum grows cubically while greedy grows linearly.

## Verification

The [Lean library](lean/GreedyTrace.lean) proves the finite cut comparisons, run bounds and exact scores. See the [scope and proof map](docs/FORMALIZATION.md), [formalization metadata](lean/palomar/GreedyTrace/formalization.yaml) and [kernel checks](docs/verification.md). To run the literal graph check, use `python3 -B checks/verify.py`.
