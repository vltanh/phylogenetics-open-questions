# Source selection and least-cut obstructions for maximum weight trace

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Checks](VERIFICATION.md) · [Sources](SOURCE_NOTES.md)

**Partial for `kececioglu1993.5`.** The Section 4.2 minimum-loss rule has no constant approximation factor on pairwise alignment graphs. The examples distinguish two ways to order the components on the frontier.

## Full row order

Use rows $(a_0,\ldots,a_{n-1},x,A)$, $(B,y,b_0,\ldots,b_{n-1})$ and $(C)$. Give each indexed pair weight one and each anchor to $C$ weight two. Only one source supercomponent is available while an indexed pair remains. The least cut discards an endpoint without earning a match. Even choosing the direction at each step yields at most $4$, against optimum $\max(4,n+2)$. The same examples work for the cheapest choice across all sources under immediate succession. The graph is a forest of maximum degree two.

For a planning horizon at most $H$, give each anchor weight $D+1$ where $D\ge H$. Even an approximate minimum-loss plan with factor $\alpha$ fails if $D\ge\alpha H$. The budget bound in the paper allows arbitrary continuation once at most $H$ indexed pairs remain.

## Immediate succession

With rows $(a_i,h_i,x_i)$ and $(y_i,j_i,b_i)$ for $0\le i<n$, and a central row $(c,d)$, connect every $a_i$ to every $b_j$. Join $c$ to the $h_i,y_i$ and $d$ to the $x_i,j_i$. With all weights one, the best source-restricted score is $4n$ and the optimum is $\max(4n,n^2+2n)$. Even arbitrary source choices, arbitrary cuts and a change of scan direction at each column cannot retain a cross edge. With variable weights the gap is unbounded on just the rows of lengths $3,3,2$.

These families address specific rules. The question allows other simple variants. Existence of a constant approximation by some other polynomial-time algorithm is a separate problem.

## Example and verification

```sh
python3 -B checks/verify.py --example 10
python3 -B checks/verify.py
```

The example lists the three-row graph, the column choices under the cheapest source policy, score $4$ and optimum $12$. The [Lean library](lean/TraceCut.lean) supplies the finite formulas, forced choices and gap certificates. The [proof map](docs/FORMALIZATION.md) distinguishes literal frontier reachability from the planning and scan interpretations in the manuscript.
