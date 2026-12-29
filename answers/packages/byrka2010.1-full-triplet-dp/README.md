# Optimal level-two networks for the full triplet set

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Sources](RESEARCH.md) · [Verification](docs/AUDIT.md)

**Claimed resolution of `byrka2010.1`.** At every finite size a chain of copies of generator A in Figure 1 of the paper is optimal. Only its bottom reticulation needs a recursive attachment. After redundant blocks are suppressed, every optimal network has at most one nontrivial child per block.

Let $F(n)$ be the excess over $\binom n3$ displayed rooted triplets. Start with $F(0)=F(1)=0$ and maximize over nonnegative integers with $a+b+c+d=n$ and $1\le d<n$.

$$
F(n)=\max\left\{F(d)+d\left[\binom{a+b+c}{2}+a(b+c)\right]+c\left[\binom a2+ab\right]\right\}.
$$

Attach individual leaves on arcs $12,13,23$ with counts $a,b,c$ and the $d$-leaf child below vertex $3$. Stop at a leaf or a cherry. Upper envelopes compute the optimum and a witnessing topology for each size through $N$ in $O(N^2)$ arithmetic work and space. For example, the optimal network on ten leaves displays 241 of 360 resolutions.

The full-input fraction is the sharp worst-case fraction for arbitrary nonnegative triplet weights. It decreases weakly to $0.610426439486259105\ldots$, the sextic root in the [related manuscript](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/vaniersel2009.7-exact-level-two). The chain proof reduces the limiting optimization to a quartic inequality.

## Compute a topology and labeling

Run with Python 3.10 or later. The optimizers use the standard library.

```sh
python3 -B checks/chain.py 10 --network --weights checks/weights.json
python3 -B checks/triplet_dp.py 7 --level 2 --network
python3 -B checks/verify.py
```

The [chain optimizer](checks/chain.py) prints the maximum scores through the requested size. With `--network` the output contains the graph. The optional [weight input](checks/weights.json) has rows `[x, y, z, w]` for $w$ copies of $xy\mid z$. Labels start at zero and weights must be nonnegative integers. Entry `position_by_label[i]` indexes the graph's `leaves` array. Labeling guarantees at least the full-input fraction of total weight. It need not maximize the given input.

The [catalogue optimizer](checks/triplet_dp.py) enumerates size vectors for levels one or two and optimizes attachment lists. Its graph check enumerates switchings. Use small sizes for this independent computation.

## Verification

The [Lean project](lean/) uses the binary generator representation. See the [scope](COVERAGE.md) for its graph interpretation and [audit](docs/AUDIT.md) for replay. The package includes the [Comparator configuration](lean/palomar/FullTripletDP/comparator.json), [source archive](palomar-source.zip), [checksum](palomar-source.zip.sha256) and [manifest](MANIFEST.sha256).
