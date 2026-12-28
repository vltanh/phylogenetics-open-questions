"""Independent checks of the orchard, its switchings and the port costs."""
from itertools import combinations, combinations_with_replacement, product

from orchard import minimum, orchard, static, tests
from verify import check_orchard, check_structure, scores, topological_order


def shape(n, edges, k=1):
    net, schedule = orchard(n, edges, k)
    order = topological_order(net)
    check_structure(net, order, False, True)
    check_orchard(net)
    retic = {v for v in order if len(net.parents[v]) == 2}
    bad = {v for v in order if net.children[v] and set(net.children[v]) <= retic}
    triples = sum(len(e) == 3 for e in edges)
    assert len(bad) == n + 2 * k * triples
    assert len(net.states) == 6*n + 2*k*len(edges) + 4*k*triples
    for subset, bound in [(bad, 1), (retic, 3)]:
        longest = {}
        for v in order:
            longest[v] = (v in subset) + max((longest[p] for p in net.parents[v]), default=0)
        assert max(longest.values()) <= bound
    return net, schedule, order, sorted(retic)


def exhaustive(n, edges):
    net, schedule, order, retic = shape(n, edges)
    best = len(order)
    for parents in product(*(net.parents[v] for v in retic)):
        actual, state = scores(net, order, dict(zip(retic, parents)))
        internal = sum(state[a] != state[b] for chain in net.ports
                       for a, b in zip(chain, chain[1:]))
        wrong = sum(all(state[p] != i for p in event.values()) for event, i in schedule)
        assert actual >= 1 + internal + wrong
        best = min(actual, best)
    assert best == minimum(n, edges)


def check_formula():
    literals = list(product(range(2), (0, 1)))
    clauses = list(combinations_with_replacement(literals, 3))
    for pair in combinations_with_replacement(clauses, 2):
        n, edges = tests(2, pair)
        sat = any(all(any(f[v] ^ neg for v, neg in c) for c in pair)
                  for f in product((0, 1), repeat=2))
        assert (static(n, edges) == 0) == sat
    n, e = tests(1, [[(0, neg)] * 3 for neg in (0, 1)])
    assert minimum(n, e, 2) >= 3
    shape(n, e, 2)


def check_gap(n, edges, k):
    mono = static(n, edges)
    bound = max(sum(v in edge for edge in edges) for v in range(n))
    cost = minimum(n, edges, k)
    assert (cost == 1) == (mono == 0)
    assert cost <= 1 + k * mono
    assert k * mono <= (cost - 1) * bound
    if mono:
        assert cost >= 1 + k


if __name__ == "__main__":
    triangle = [(0, 1), (1, 2), (0, 2)]
    exhaustive(2, [(0, 1)])
    exhaustive(3, [(0, 1, 2)])
    exhaustive(3, triangle)
    blocks = [e for e in triangle for _ in range(3)]
    assert static(3, blocks) == 3 and minimum(3, blocks) == 2
    check_formula()
    triples = list(combinations(range(5), 3))
    shape(5, triples, 2)
    for size in range(1, len(triples) + 1):
        for family in combinations(triples, size):
            check_gap(5, family, 2)
    print("Orchard reductions, state changes, score minima and Boolean tests passed.")
