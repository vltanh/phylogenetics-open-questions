"""Independently enumerate incoming-edge choices and all root paths."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from verify import Network, pair_triples


def examples(c=1, d=1, branch=1, x=1, y=1):
    """Give T and N of Figure 1, using the vertex order of the Lean model."""
    if min(c, d, branch, x, y) <= 0:
        raise ValueError("Lengths must be positive")
    lower = {(1, 3): (branch,), (3, 5): (x,), (3, 6): (y,),
             (4, 5): (x,), (4, 6): (y,)}
    separated = lower | {(0, 1): (c,), (1, 2): (d,), (2, 4): (branch,),
                         (2, 3): (branch+d,)}
    mixed = lower | {(0, 1): (c, c+d), (1, 4): (branch+d,)}
    return Network(separated, (5, 6)), Network(mixed, (5, 6))


def triples(network):
    """Pick a weighted parent for every nonroot vertex and trace both leaves."""
    incoming = defaultdict(list)
    for (u, v), lengths in network.edges.items():
        assert u < v and min(lengths) > 0
        incoming[v].extend((u, length) for length in sorted(lengths))
    vertices = set(incoming) | {network.root}
    for v in vertices:
        degree = sum(a == v for a, _ in network.edges)
        assert (degree == 0) == (v in network.taxa)
        assert v == network.root or degree != 1
    result = set()
    for choices in product(*incoming.values()):
        parent = dict(zip(incoming, choices, strict=True))
        depth = {network.root: 0}
        for v in sorted(incoming):
            u, length = parent[v]
            depth[v] = depth[u] + length
        a, b = network.taxa
        ancestors = {a}
        while a != network.root:
            a = parent[a][0]
            ancestors.add(a)
        while b not in ancestors:
            b = parent[b][0]
        h = depth[b]
        result.add((h, *(depth[v]-h for v in network.taxa)))
    return result


def check(c, d, branch, x, y):
    t, n = examples(c, d, branch, x, y)
    assert t.nelp() and not n.nelp()
    assert t.displays() == n.displays()
    s = c + branch
    expected = {(s+i*d, x, y) for i in range(3)}
    for j in range(2):
        expected.add((c+j*d, branch+x, branch+d+y))
        expected.add((c+j*d, branch+d+x, branch+y))
    for network in t, n:
        assert pair_triples(network) == expected == triples(network)
        for tip, tail in zip(network.taxa, (x, y), strict=True):
            counts = Counter(sum(e[2] for e in p) for p in network.paths(tip))
            assert counts == {s+tail: 1, s+d+tail: 1 if network is t else 2, s+2*d+tail: 1}
    return expected


if __name__ == "__main__":
    for params in product((1, 2, Fraction(2, 3)), repeat=5):
        check(*params)
    print(sorted(check(1, 1, 1, 1, 1)))
