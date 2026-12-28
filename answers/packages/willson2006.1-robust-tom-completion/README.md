# Sharp noise bounds for reconstructing tree-like originating networks

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/TomCompletion/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The source for willson2006.1 is a finite proper rooted TOM network. The base contains the root, all leaves and every vertex with one child. Additional observations and zero originating weights at hybrids are permitted. Distances are weighted symmetric differences of ancestor sets.

Let $\lambda>0$ be a lower bound on the positive originating weights. Each supplied distance may differ from the true distance by at most $\varepsilon$. The algorithm needs the root label and $\varepsilon$. It does not use $\lambda$.

| Target | Guarantee |
| --- | --- |
| Labelled topology | Exact if $4\varepsilon<\lambda$ |
| Depth with topology recovered | Error at most $3\varepsilon/2$ |
| Regular weight | Error at most $2\varepsilon$ |
| Hybrid weight | Error at most $3\varepsilon$ |
| Support of positive weights | Exact if $6\varepsilon<\lambda$ |

The strict inequalities matter. At $4\varepsilon=\lambda$ a star below the root stem and its resolution can fit the same distances. At $6\varepsilon=\lambda$ the graph is recoverable but a hybrid can have either zero or positive weight. The latter example also attains the uniform depth and weight error bounds.

## Reconstruction

For observed $a,b$ and root $r$, define
$G_{ab}=(D_{ra}+D_{rb}-D_{ab})/2$.
Every vertex is the most recent common ancestor of an observed pair, allowing repetition. This vertex is ancestral to $c$ exactly when both $G_{ab}-G_{ac}$ and $G_{ab}-G_{bc}$ are at most $2\varepsilon$ under the topology promise. Each contrast cancels one root entry. Group identical signatures, then search for parents among pairs sharing an endpoint with the chosen representative.

The [reference program](algorithm/reconstruct.py) uses $O(m^3)$ arithmetic operations and $O(m^2)$ space for $m$ observations. The maximum number of vertices is $1+\binom m2$, attained by a network of nested intervals. See the [source discussion](docs/source-audit.md).

```sh
python3 -B algorithm/reconstruct.py --input checks/hybrid.json
python3 -B checks/verify.py
```

Input JSON has distinct `labels`, the observed `root`, `epsilon` and a square `distances` matrix in label order. Integers, decimals and quoted fractions are accepted. The output gives labelled vertices, pair representatives, arcs, estimated depths and clipped originating weights. The bit `above_support_threshold` tests whether the estimate exceeds $3\varepsilon$. Interpret it as exact support only under the stronger separation.

In [the example](checks/hybrid.json), the pair `k,u` has estimated weight 3. Its true weight can be 0 or 6. The pair `j,u` has estimated weight 10 and depth $93/2$. Figure 1 in the paper gives both sources. The program assumes the model and a valid error bound. An output on arbitrary data does not certify those premises.

## Proof boundary

Lean proves the pair representation, rooted contrasts, signature refinement and order tests, preservation of observed labels, parent selection, clipped weight and support bounds, explicit lower bounds and the sharp vertex bound.

Lean works in the finite ancestry order with arcs defined by covers. The correspondence with the graphical presentation, running time and Python implementation are outside the kernel proofs. The finite examples in the proof use explicit meet and weight tables.

See [credits](docs/CREDITS.md) for attribution.
