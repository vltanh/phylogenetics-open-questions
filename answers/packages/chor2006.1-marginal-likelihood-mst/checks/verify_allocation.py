"""Finite exact checks for posterior edge weights and connected covers."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random


def random_binary(m, rand):
    subtrees = list(range(1, m))
    edges = []
    children = {}
    for parent in range(m, 2*m-2):
        left = subtrees.pop(rand.randrange(len(subtrees)))
        right = subtrees.pop(rand.randrange(len(subtrees)))
        children[parent] = (left, right)
        edges.extend(((parent, left), (parent, right)))
        subtrees.append(parent)
    edges.append((0, subtrees[0]))
    return edges, children


def spans(m, edges, children):
    descendants = {i: frozenset((i,)) for i in range(m)}
    for parent, (a, b) in children.items():
        descendants[parent] = descendants[a] | descendants[b]
    return {
        S: frozenset(i for i, (u, v) in enumerate(edges)
                     if set(S) & descendants[v] and set(S) - descendants[v])
        for size in range(2, m+1) for S in combinations(range(m), size)
    }


def test_allocation(m, r, denominator, rand):
    edges, children = random_binary(m, rand)
    spans_by_set = spans(m, edges, children)
    channels = []
    for _ in edges:
        permutations = [rand.sample(range(r), r) for _ in range(denominator)]
        channels.append([[sum(p[a] == b for p in permutations) for b in range(r)]
                         for a in range(r)])
    # Unit of modified probability is denominator ** (-len(edges)).
    unit_count = denominator**len(edges)
    mass = defaultdict(int)
    marginal = {S: defaultdict(int) for S in spans_by_set}
    hidden = defaultdict(list)
    for row in product(range(r), repeat=2*m-2):
        w = prod(M[row[u]][row[v]] for M, (u, v) in zip(channels, edges))
        if not w:
            continue
        x = row[:m]
        mass[x] += w
        hidden[x].append((row, w))
        for S in spans_by_set:
            marginal[S][tuple(x[i] for i in S)] += w
    assert sum(mass.values()) == r * unit_count
    for x, n in mass.items():
        # exp(n * w_e) is rational, so none of the comparisons need logs.
        weights = []
        for (u, v), M in zip(edges, channels):
            pairs = Counter()
            parent = Counter()
            for row, w in hidden[x]:
                pairs[row[u], row[v]] += w
                parent[row[u]] += w
            ratio = prod(Fraction(q * denominator, parent[a] * M[a][b])**q
                         for (a, b), q in pairs.items())
            assert ratio >= 1
            weights.append(ratio)
        assert prod(weights) == Fraction(unit_count, n)**n
        for S, span in spans_by_set.items():
            s = marginal[S][tuple(x[i] for i in S)]
            assert prod(weights[i] for i in span) >= Fraction(unit_count, s)**n


def check_connected_cover(sets, m, size):
    assert all(2 <= len(S) <= size for S in sets)
    assert len(sets) <= m-1
    seen = {0}
    while True:
        more = seen.union(*(set(S) for S in sets if seen.intersection(S)))
        if more == seen:
            break
        seen = more
    assert seen == set(range(m))


def test_cover(m, rand):
    edges, children = random_binary(m, rand)
    spans_by_set = spans(m, edges, children)
    top = edges[-1][1]
    depth = {0: 0}
    for u, v in reversed(edges):
        depth[v] = depth[u] + 1
    for h in range(1, 5):
        loads = Counter()
        scenarios = 0
        for residue in range(h):
            cuts = {v for v in children if depth[v] % h == residue}
            for choices in product((0, 1), repeat=m-2):
                rep = {v: v for v in range(m)}
                for u, choice in zip(children, choices):
                    rep[u] = rep[children[u][choice]]
                def frontier(v):
                    if v in cuts or v < m:
                        return [rep[v]]
                    a, b = children[v]
                    return frontier(a) + frontier(b)
                sets = [tuple(sorted([0] + frontier(top)))]
                for v in cuts:
                    a, b = children[v]
                    sets.append(tuple(sorted(frontier(a) + frontier(b))))
                check_connected_cover(sets, m, 2**h)
                scenarios += 1
                for S in sets:
                    loads.update(spans_by_set[S])
        assert all(h * load <= scenarios * (h+1) for load in loads.values())


def test_triples(m, rand):
    edges, children = random_binary(m, rand)
    spans_by_set = spans(m, edges, children)
    top = edges[-1][1]
    loads = Counter()
    scenarios = 0
    for choices in product((0, 1), repeat=m-2):
        rep = {v: v for v in range(m)}
        groups = defaultdict(list)
        for u, choice in zip(children, choices):
            a, b = children[u]
            rep[u] = rep[children[u][choice]]
            groups[rep[u]].append({rep[a], rep[b]})
        sets = [(0, rep[top])]
        for stack in groups.values():
            while stack:
                S = stack.pop()
                if stack:
                    S = S | stack.pop()
                sets.append(tuple(sorted(S)))
        check_connected_cover(sets, m, 3)
        assert sum(len(S) - 1 for S in sets) == m-1
        scenarios += 1
        for S in sets:
            loads.update(spans_by_set[S])
    assert all(3 * load <= 5 * scenarios for load in loads.values())


def main():
    rand = Random(1994)
    for m in range(2, 6):
        for r in (2, 3, 4):
            for _ in range(3):
                test_allocation(m, r, 2, rand)
    for m in range(2, 11):
        for _ in range(3):
            test_cover(m, rand)
            test_triples(m, rand)
    print("Exact posterior allocations and connected-cover bounds passed.")


if __name__ == "__main__":
    main()
