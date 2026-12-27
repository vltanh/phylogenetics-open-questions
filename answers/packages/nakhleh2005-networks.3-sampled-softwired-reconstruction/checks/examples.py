"""Independent checks on temporal branching histories, stacks and joint observations."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import exp

from reconstruct import binary_lift, decode, expand, nested, patterns, recover


def parents_of(edges):
    parents = defaultdict(set)
    for u, v in edges:
        parents[v].add(u)
        parents[u]
    return parents


def descendant_sets(edges, tips):
    nodes = {v for edge in edges for v in edge} | set(tips.values())
    result = {v: frozenset() for v in nodes}
    for x, v in tips.items():
        result[v] = frozenset([x])
    for _ in range(len(nodes)):
        changed = False
        for u, v in edges:
            if not result[v] <= result[u]:
                result[u] |= result[v]
                changed = True
        if not changed:
            return result
    raise AssertionError("unstable reachability")


def switched(edges, tips):
    parents = parents_of(edges)
    hybrids = [v for v, incoming in parents.items() if len(incoming) == 2]
    for selected in product(*(parents[v] for v in hybrids)):
        choice = dict(zip(hybrids, selected))
        kept = {(u, v) for u, v in edges if choice.get(v, u) == u}
        values = descendant_sets(kept, tips)
        yield (choice, frozenset(c for c in values.values() if c and len(c) < len(tips)))


def diagram(edges, tips):
    """Use arc paths through reticulations to construct the graph directly."""
    h = descendant_sets(edges, tips)
    parents = parents_of(edges)
    hybrid = {v for v, incoming in parents.items() if len(incoming) == 2}
    plain = set(parents) - hybrid
    vertices = frozenset(h[v] for v in plain)
    assert len(vertices) == len(plain)
    arcs = set()
    for x, y in edges:
        if x in hybrid:
            continue
        while y in hybrid:
            (y,) = (v for u, v in edges if u == y)
        arcs.add((h[x], h[y]))
    assert len(arcs) == sum(u in plain for u, v in edges)
    return vertices, frozenset(arcs)


def signature(edges, tips):
    """A labelled isomorphism test for stack-free inputs."""
    h = descendant_sets(edges, tips)
    code = {v: (h[v], len(pred)) for v, pred in parents_of(edges).items()}
    assert len(set(code.values())) == len(code)
    return frozenset((code[u], code[v]) for u, v in edges)


def trials(edges, tips, stack=False, replay=False):
    h = descendant_sets(edges, tips)
    required = frozenset((h[u], h[v]) for u, v in edges)
    rows = list(switched(edges, tips))
    menu = Counter(tree for _, tree in rows)
    reports = [nested(tips, tree) for tree in menu]
    possible = frozenset().union(*reports)
    target = diagram(edges, tips)
    assert required <= possible
    assert decode(tips, required) == decode(tips, possible) == target
    if replay:
        for row in reports:
            assert decode(tips, required | row) == target
        for pair in required:
            witness = next(row for row in reports if pair in row)
            assert pair in witness
    if stack:
        try:
            binary_lift(tips, target)
        except ValueError as exc:
            assert "stack" in str(exc)
        else:
            raise AssertionError("compressed high indegree lost")
    else:
        support = {p for tree in menu for p in patterns(tips, tree)}
        assert signature(*recover(tips, support)) == signature(edges, tips)
        assert signature(*binary_lift(tips, target)) == signature(edges, tips)
    return menu, possible


def histories(order):
    if len(order) == 1:
        yield set(), {order[0]: ("root",)}
        return
    labels = order[:-1]
    for edges, tips in histories(labels):
        for size in (1, 2):
            for partners in combinations(labels, size):
                e, t = edges.copy(), tips.copy()
                expand(e, t, order[-1], partners)
                yield e, t


def exhaustive(n):
    topologies = set()
    support_map = {}
    for order in permutations(range(n)):
        for e, t in histories(order):
            key = signature(e, t)
            if key in topologies:
                continue
            topologies.add(key)
            menu, _ = trials(e, t, replay=n <= 4)
            assert support_map.setdefault(frozenset(menu), key) == key
    return len(topologies)


def stacked(cross):
    edges = {(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (7, 9), (8, 9), (9, 14)}
    edges.update((u, u + 7) for u in range(3, 7))
    for p, h in enumerate([7, 8, 7, 8] if cross else [7, 7, 8, 8], 3):
        edges.add((p, h))
    return edges, dict(zip("abcde", range(10, 15)))


def pooled(turn):
    edges = {(0, 1), (0, 2), (1, 3), (2, 3), (4, 6), (5, 6)}
    if turn:
        edges.update({(1, 4), (2, 10), (3, 5), (4, 7), (5, 9), (6, 8)})
    else:
        edges.update({(1, 7), (2, 5), (3, 4), (4, 8), (5, 10), (6, 9)})
    return edges, dict(zip("axby", range(7, 11)))


def compare():
    a, first = stacked(False)
    b, second = stacked(True)
    assert {v for u, v in a if u == 3} & {v for u, v in a if u == 4}
    assert not ({v for u, v in b if u == 3} & {v for u, v in b if u == 4})
    m, q = trials(a, first, stack=True)
    assert (m, q) == trials(b, second, stack=True)
    assert len(m) == 4 and set(m.values()) == {2}
    a, first = pooled(False)
    b, second = pooled(True)
    m, q = trials(a, first, replay=True)
    p, r = trials(b, second, replay=True)
    assert set().union(*m) == set().union(*p)
    assert q != r and m != p and signature(a, first) != signature(b, second)
    assert {c for c in set().union(*m) if len(c) > 1} == {
        frozenset(c) for c in ["abx", "bx", "ax", "by", "bxy"]
    }


def probabilities():
    edges, tips = pooled(False)
    rows = [nested(tips, tree) for _, tree in switched(edges, tips)]
    true = diagram(edges, tips)
    h = descendant_sets(edges, tips)
    required = {(h[u], h[v]) for u, v in edges}
    eta = Fraction(1, 10)
    # Within each record the retention indicators are completely dependent.
    laws = []
    for i in range(6):
        law = {frozenset(): Fraction(1, 2)}
        for j, row in enumerate(rows):
            law[row] = (Fraction(2, 5) if i % 4 == j else Fraction(1, 5)) / 2
        assert sum(law.values()) == 1
        assert all(sum(w for row, w in law.items() if pair in row) >= eta for pair in required)
        laws.append(law)
    distribution = {frozenset(): Fraction(1)}
    for m, law in enumerate(laws, 1):
        new = defaultdict(Fraction)
        for old, mass in distribution.items():
            for row, prob in law.items():
                new[old | row] += mass * prob
        distribution = new
        assert sum(distribution.values()) == 1
        error = sum(val for menu, val in distribution.items() if decode(tips, menu) != true)
        union = sum(prod_miss(laws[:m], pair) for pair in required)
        assert error <= union <= len(required) * (1 - eta) ** m
    for b in (1, 2, 4):
        dist = [Fraction(1)]
        for m in range(1, 121):
            p = eta if m % 2 else 2 * eta
            dist = [x*(1-p) + y*p for x, y in zip(dist + [0], [0] + dist)]
            mu = m * eta
            if mu > 2*b:
                assert sum(dist[:2*b+1]) <= exp(-(mu-2*b)**2/(2*mu))


def prod_miss(laws, pair):
    miss = Fraction(1)
    for law in laws:
        miss *= sum(w for row, w in law.items() if pair not in row)
    return miss


def run():
    compare()
    probabilities()
    print("Verified conditional tests, stack and pooled obstructions, and sampling bounds.")
    for n in range(2, 6):
        print(f"n={n}: recovered {exhaustive(n)} labelled temporal tree-child topologies.")


if __name__ == "__main__":
    run()
