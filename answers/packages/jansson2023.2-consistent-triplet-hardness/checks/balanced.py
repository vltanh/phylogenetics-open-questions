"""Compare cut reductions with child-path scores and colored graph edges."""
from collections import Counter
from itertools import combinations, product
from random import Random

from verify import cuts, displayed, leaf_paths, trees


def marked(edges):
    incoming = Counter()
    out = []
    for a, b in edges:
        for u, v in ((a, b), (b, a)):
            out.append((2*u, 2*u + 1, 2*v + incoming[v] % 2))
            incoming[v] += 1
    return out


def check_tags():
    for n in range(2, 4):
        pairs = tuple(combinations(range(n), 2))
        by_q = {q: [leaf_paths(tree)[0] for tree in trees(tuple(range(2*n)), q)]
                for q in range(2, n+2)}
        for bits in product((0, 1), repeat=len(pairs)):
            edges = [e for e, used in zip(pairs, bits) if used]
            arcs = edges + [(v, u) for u, v in edges]
            for tags in product((0, 1), repeat=len(arcs)):
                triples = [(2*u, 2*u+1, 2*v+b) for (u, v), b in zip(arcs, tags)]
                assert len(set(triples)) == len(arcs)
                for q, paths in by_q.items():
                    value = max(sum(displayed(path, *t) for t in triples) for path in paths)
                    expected = cuts(edges, n, 2) if q == 2 else 2*cuts(edges, n, q-1)
                    assert value == expected
            check_load(edges)


def check_load(edges):
    d = Counter(v for e in edges for v in e)
    obs = Counter(t for triple in marked(edges) for t in triple)
    for v, degree in d.items():
        assert sorted((obs[2*v], obs[2*v + 1])) == [degree + degree//2, degree + (degree+1)//2]


def graph(k, edges):
    out = []
    for l, (u, v) in enumerate(edges):
        block = [('w', l, i) for i in range(k)]
        out.extend(combinations(block, 2))
        for t in (u, v):
            for j, w in enumerate(block):
                if j >= 2:
                    out.append((('v', t, 0), w))
                for i in range(2, k):
                    if i != j:
                        out.append((('v', t, i), w))
        out.append((('v', u, 0), ('v', v, 0)))
    return out


def decode(k, colors, v):
    active = set(range(k)) - {colors['v', v, i] for i in range(2, k)}
    return min(active) < colors['v', v, 0]


def check_graph(k, edges, rng):
    expanded = graph(k, edges)
    d = Counter(v for e in expanded for v in e)
    h = k*(k-1)//2 + 2*k*(k-2)
    assert max(d.values()) <= 3*(k-1)
    assert not any(u == v for u, v in expanded)
    assert len(set(map(frozenset, expanded))) == len(expanded) == (h+1)*len(edges)
    ids = {v: i for i, v in enumerate(d)}
    check_load([(ids[u], ids[v]) for u, v in expanded])
    for colors in product((0, 1), repeat=1 + max(v for e in edges for v in e)):
        c = {(t, v, i): colors[v] if t == 'v' and i == 0 else i for t, v, i in d}
        assert sum(c[u] != c[v] for u, v in expanded) == h*len(edges) + sum(
            colors[u] != colors[v] for u, v in edges)
    candidates = product(range(k), repeat=len(d)) if len(d) <= 7 else (
        tuple(rng.randrange(k) for _ in d) for _ in range(300))
    for row in candidates:
        c = dict(zip(d, row))
        assert sum(c[u] != c[v] for u, v in expanded) <= h*len(edges) + sum(
            decode(k, c, u) != decode(k, c, v) for u, v in edges)


if __name__ == '__main__':
    check_tags()
    rng = Random(119504)
    for k in range(3, 9):
        for E in [[(0, 1)], list(combinations(range(4), 2)),
                  [(u, v) for u in range(3) for v in range(3, 6)]]:
            check_graph(k, E, rng)
    print('Outgroup choices, tag loads, degree bounds and palette scores passed.')
