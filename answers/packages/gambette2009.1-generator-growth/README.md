# Exact counts and logarithmic growth of level-k network generators

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source conventions](docs/source-audit.md) · [Proof guide](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**gambette2009.1 · Partial · AI reviewed and Lean verified**

Let $g_k$ count level-$k$ generators in [Gambette, Berry and Paul, Definition 2.1](https://doi.org/10.1007/978-3-642-02441-2_26). Vertices are unlabelled, parallel arcs are allowed and biconnectivity refers to deleting a vertex in the underlying undirected graph.

$$
\frac{k!}{8}\le g_k\le\frac{12^k(2k)!}{2\,k!}\le\frac{48^k k!}{2} \qquad(k\ge2).
$$

The upper bounds hold from level one. In particular $\log g_k=k\log k+O(k)$ and $\log g_k/(k\log k)\to1$. The bounds leave an exponential factor unresolved.

[Lean](lean/GeneratorGrowth.lean) proves the growth bounds and a finite exact formula. A signed sum over terminal branch orbits cancels each graph with a cut vertex. The paper derives a recurrence for this sum and gives a $k^{O(\log k)}$ evaluation. The recurrence, cost analysis and implementations are outside Lean.

Compute the sequence or compare the independent checks using Python 3.11 or later.

```sh
python3 -B code/count.py 10
python3 -B checks/verify.py
```

The [forward evaluator](code/count.py) processes source cycles in batches. The [reverse check](checks/by_depth.py) uses distance from sinks. [Matrix enumeration](checks/check_generators.py) checks the isomorphism quotient directly.

The [theorem map](docs/theorem-map.tsv) connects the numbered results to the [Challenge](lean/palomar/GeneratorGrowth/Challenge.lean), [Solution](lean/palomar/GeneratorGrowth/Solution.lean) and [Comparator](lean/palomar/GeneratorGrowth/comparator.json).
