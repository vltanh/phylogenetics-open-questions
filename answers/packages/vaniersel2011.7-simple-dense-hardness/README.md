# Reconstructing hidden tree pairs and optimizing simple networks from triplets

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**vaniersel2011.7 · Claimed extension · AI reviewed and Lean verified**

The [published result](../vaniersel2011.7-dense-simple-complexity/README.md) gives optimization hardness. The draft gives a single dense positive triplet instance of minimum simple level $h+1$ on $n+2$ labels for a pair with hybridization number $h$ on $n$ labels. This instance realizes every threshold $k\mapsto k+1$.

The [decoder](checks/hidden.py) recovers and counts unordered pairs of binary source trees in $O(n^4)$ time. For a prime pair, the explanation is unique. The number of disputed triples satisfies $d\ge\binom{n-1}{2}$ sharply. [Network reconstruction](checks/witness.py) with subset memoization then takes $O(2^{\sqrt{2d}}\,\mathrm{poly}(n))$ time.

## Example

In the `checks` directory, use integer leaves and `node` to order each binary fork. An input row `(a,b,c)` with `a < b` represents $ab\mid c$.

```python
from hidden import explanations, simple_optimum
from reduce import convert, hybrid, leaves, node, triplets
from witness import realization

u = node(node(0, 1), 2)
v = node(0, node(1, 2))
a, b = convert(u, v)
X = leaves(a)
rows = triplets(a) | triplets(b)
assert explanations(X, rows) == 1
cost, (first, second) = simple_optimum(X, rows)
net = realization(first, second)
assert net.check(first, second) == cost == hybrid(u, v) + 1
```

Lean proves the SN-set criterion, simplicity of every reduced witness, the local quartet mask calculation, the ambiguity bound and propagation of a common flip. The stacking, exact cost and threshold arguments use CostLaws and Optima for restricted hybridization, common clades, leaf insertion and the equality of minima. Section 2 justifies these hypotheses on paper. The recognition algorithm, runtime and sharpness family are paper results with executable tests. See the [model and proof scope](docs/REPORT.md).
