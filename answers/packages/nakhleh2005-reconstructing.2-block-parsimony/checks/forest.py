"""Sankoff recurrences on induced forests and common switching search."""

from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import count

from network import Result
from solve import exact


def forest(net, data, nodes, bits, pinned):
    """Charge arcs by head. An outside parent must be in pinned."""
    parents = {v: net.parent(v, bits.get(v, 0)) for v in nodes}
    words = {v: [] for v in nodes}
    cost = 0
    alphabet = range(data.p)
    penalty = len(nodes) + 1
    for i, (col, w) in enumerate(zip(data.columns, data.weights)):
        table = {}
        for v in nodes:
            mask = col[v] if v not in pinned else col[v] & (1 << pinned[v][i])
            assert mask
            table[v] = [0 if mask >> a & 1 else penalty for a in alphabet]
            u = parents[v]
            if u is not None and u not in parents:
                for a in alphabet:
                    table[v][a] += a != pinned[u][i]
        subtotal = 0
        for v in reversed(nodes):
            u = parents[v]
            if u in parents:
                limit = min(table[v]) + 1
                for a in alphabet:
                    table[u][a] += min(table[v][a], limit)
            else:
                subtotal += min(table[v])
        cost += w * subtotal
        for v in nodes:
            u = parents[v]
            if u in parents:
                a = min(alphabet, key=lambda z: table[v][z] + (z != words[u][i]))
            else:
                a = min(alphabet, key=table[v].__getitem__)
            words[v].append(a)
    return cost, {v: tuple(xs) for v, xs in words.items()}


def fixed(net, data, bits=None):
    """Optimize the extension for a supplied switching or the first display."""
    data.check(net)
    bits = (0,) * len(net.V) if bits is None else tuple(bits)
    price, labels = forest(net, data, net.V, dict(enumerate(bits)), {})
    return Result(price, bits, tuple(labels[v] for v in net.V)).check(net, data)


@dataclass(frozen=True)
class Certificate:
    lower: int
    tension: tuple
    vote: Result
    refined: Result


def certificate(net, data, width=1, forced=None):
    """Concatenate optimal private witnesses, vote, then optimize their display."""
    assert width >= 1
    data.check(net)
    forced = forced or {}
    net.check_forced(forced)
    lower = 0
    joined = [[] for _ in net.V]
    regret = [[0, 0] for _ in net.V]
    for start in range(0, len(data.weights), width):
        part = data.take(range(start, min(start + width, len(data.weights))))
        out = exact(net, part, forced)
        lower += out.cost
        for v in net.V:
            joined[v].extend(out.words[v])
            if len(net.pa[v]) == 2 and v not in forced:
                offers = [part.distance(out.words[v], out.words[u]) for u in net.pa[v]]
                val = min(offers)
                assert offers[out.bits[v]] == val
                for b, term in enumerate(offers):
                    regret[v][b] += term - val
    tension = tuple(map(min, regret))
    bits = tuple(forced.get(v, int(pair[1] < pair[0])) for v, pair in enumerate(regret))
    vote = Result(lower + sum(tension), bits, tuple(map(tuple, joined))).check(net, data, forced)
    refined = fixed(net, data, bits)
    assert lower <= refined.cost <= vote.cost <= (net.level + 1) * lower
    return Certificate(lower, tension, vote, refined)


@dataclass(frozen=True)
class Bound:
    lower: int
    solution: Result


def search(net, data, width=1, limit=None):
    """Best-first branching on conflicts. A node budget returns a valid interval."""
    assert limit is None or limit >= 0
    incumbent = fixed(net, data)
    order = count()
    heap = [(0, next(order), {})]
    visited = 0
    while heap and heap[0][0] < incumbent.cost and (limit is None or visited < limit):
        inherited, _, forced = heappop(heap)
        c = certificate(net, data, width, forced)
        visited += 1
        assert inherited <= c.lower
        if c.refined.cost < incumbent.cost:
            incumbent = c.refined
        if c.lower < incumbent.cost:
            v = max(net.V, key=c.tension.__getitem__)
            assert c.tension[v] > 0 and v not in forced
            for bit in (0, 1):
                heappush(heap, (c.lower, next(order), {**forced, v: bit}))
    lower = min(incumbent.cost, heap[0][0]) if heap else incumbent.cost
    return Bound(lower, incumbent)
