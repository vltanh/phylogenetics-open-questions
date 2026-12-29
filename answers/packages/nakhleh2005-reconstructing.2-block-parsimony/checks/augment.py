"""Fixed-tree transfer selection and blockwise displays on a ranked species tree."""

from dataclasses import dataclass
from fractions import Fraction

from forest import fixed
from network import Block, Network


def candidates(tree, rank):
    """Use the lower endpoint of each original tree edge as its name."""
    tree.binary()
    assert len(rank) == len(tree.V) and all(isinstance(t, int) for t in rank)
    assert all(len(tree.pa[v]) == 1 and rank[tree.pa[v][0]] < rank[v]
               for v in tree.V[1:])
    return tuple((v, q) for v in tree.V[1:] for q in tree.V[1:]
                 if rank[tree.pa[v][0]] < rank[tree.pa[q][0]] < rank[v])


@dataclass(frozen=True)
class Placement:
    net: Network
    original: tuple
    recipients: dict
    coparent: tuple
    vertical: tuple

    def lift(self, block):
        columns = []
        for col in block.columns:
            lifted = [(1 << block.p) - 1] * len(self.net.V)
            for v, i in enumerate(self.original):
                lifted[i] = col[v]
            columns.append(tuple(lifted))
        return Block(block.p, tuple(columns), block.weights)

    def score(self, block, active=()):
        bits = [0] * len(self.net.V)
        for edge in active:
            bits[self.recipients[edge]] = 1
        return fixed(self.net, self.lift(block), bits)


def place(tree, rank, pairs):
    """Subdivide each selected edge once. Check both clocks on the output."""
    parents = list(tree.pa)
    order = [(t, 0) for t in rank]
    strict = list(rank)
    heads = {}
    used = set()
    for v, q in pairs:
        assert 0 < v < len(tree.V) and 0 < q < len(tree.V)
        assert v != q and not {v, q}.intersection(used)
        used.update((v, q))
        u, p = tree.pa[v][0], tree.pa[q][0]
        assert rank[u] < rank[p] < rank[v]
        d = len(parents)
        heads[v, q] = d + 1
        parents.extend(((u,), (p, d)))
        parents[v], parents[q] = (d,), (d + 1,)
        order.extend(((rank[p], 1), (rank[p], 2)))
        strict.extend([Fraction(rank[p] + min(rank[v], rank[q]), 2)] * 2)
    vertices = sorted(range(len(parents)), key=order.__getitem__)
    index = {v: i for i, v in enumerate(vertices)}
    net = Network([tuple(index[u] for u in parents[v]) for v in vertices])
    net.binary()
    assert {index[v] for v in tree.tips} == net.tips
    co = tuple(order[v][0] for v in vertices)
    vert = tuple(strict[v] for v in vertices)
    for i in net.V[1:]:
        ps = net.pa[i]
        assert vert[ps[0]] < vert[i]
        if len(ps) == 1:
            assert co[ps[0]] < co[i]
        else:
            assert co[ps[0]] == co[ps[1]] == co[i]
            assert vert[ps[1]] == vert[i]
    return Placement(net, tuple(index[v] for v in tree.V),
                     {e: index[h] for e, h in heads.items()}, co, vert)


def choose(gains, width, budget):
    """Greedy matching for sums of block maxima. Stop at zero marginal gain."""
    best = [0] * width
    selected = []
    available = list(gains)
    while available and len(selected) < budget:
        def marginal(edge):
            return sum(max(0, val - prev) for val, prev in zip(gains[edge], best))

        pick = max(available, key=marginal)
        if not marginal(pick):
            break
        selected.append(pick)
        best = list(map(max, best, gains[pick]))
        available = [e for e in available if not set(pick).intersection(e)]
    return tuple(selected), tuple(best)


@dataclass(frozen=True)
class Plan:
    placement: Placement
    pairs: tuple
    base: tuple
    gains: dict
    witnesses: tuple
    lower: int

    @property
    def cost(self):
        return sum(w.cost for w in self.witnesses)


def augment(tree, rank, data, blocks, budget):
    """Return a feasible cost and a lower bound for arbitrary transfer placements."""
    assert isinstance(budget, int) and budget >= 0
    menu = candidates(tree, rank)
    data.check(tree)
    assert all(col[v] == (1 << data.p) - 1 for col in data.columns
               for v in tree.V if v not in tree.tips)
    blocks = tuple(tuple(b) for b in blocks)
    assert sorted(i for b in blocks for i in b) == list(range(len(data.columns)))
    parts = tuple(data.take(b) for b in blocks)
    base = tuple(fixed(tree, part).cost for part in parts)
    gains = {}
    for e in menu:
        one = place(tree, rank, [e])
        gains[e] = tuple(max(0, c - one.score(b, [e]).cost) for c, b in zip(base, parts))
    selected, credit = choose(gains, len(parts), budget)
    out = place(tree, rank, selected)
    witnesses = []
    for i, b in enumerate(parts):
        active = [next(e for e in selected if gains[e][i] == credit[i])] if credit[i] else []
        result = out.score(b, active)
        assert result.cost == base[i] - credit[i]
        witnesses.append(result)
    lower = sum(max((c + budget) // (budget + 1), c - budget * sum(b.weights))
                for b, c in zip(parts, base))
    return Plan(out, selected, base, gains, tuple(witnesses), lower)
