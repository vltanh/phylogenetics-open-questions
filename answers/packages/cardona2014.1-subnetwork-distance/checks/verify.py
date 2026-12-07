"""Exhaustive tests over every forward-edge subset up to five vertices."""
from collections import Counter
from itertools import combinations, permutations
from distance import cone, canonical_code, distance


def brute(graph, labels):
    return min((tuple(labels.get(v, -1) for v in order),
                tuple(int(w in graph[v]) for v in order for w in order))
               for order in permutations(graph))


def parameter(graph):
    indeg = Counter(w for children in graph.values() for w in children)
    return max([1] + [min(indeg[w] for w in children) for children in graph.values() if children])


def split_round(graph, colours, t):
    def signature(v):
        incoming = sorted(colours[u] for u in graph if v in graph[u])
        outgoing = sorted(colours[u] for u in graph[v])
        return colours[v], tuple(incoming), tuple(outgoing)
    distinct = sorted({signature(v) for v in graph})
    refined = {v: distinct.index(signature(v)) for v in graph}
    sizes = Counter(refined.values())
    return {v: (1, v) if sizes[k] <= t else (0, k) for v, k in refined.items()}


def main():
    cases = cones = coded = 0
    oracle_to_code = {}
    code_to_oracle = {}
    for n in range(1, 6):
        arcs = list(combinations(range(n), 2))
        for mask in range(1 << len(arcs)):
            g = {v: set() for v in range(n)}
            for i, (v, w) in enumerate(arcs):
                if mask & (1 << i):
                    g[v].add(w)
            labels = {v: i for i, v in enumerate(v for v in g if not g[v])}
            cases += 1
            for v in g:
                h = cone(g, v)
                t = parameter(h)
                assert t <= parameter(g)
                colours = {u: (0, labels[u]) if u in labels else (1, 0) for u in h}
                for _ in range(len(h)):
                    colours = split_round(h, colours, t)
                assert len(set(colours.values())) == len(h)
                cones += 1
                if t == 1:
                    c, b = canonical_code(h, labels), brute(h, labels)
                    assert oracle_to_code.setdefault(b, c) == c
                    assert code_to_oracle.setdefault(c, b) == b
                    coded += 1
    for k in [3, 16, 100]:
        hybrid, leaf = 2*k+1, 2*k+2
        g = {0: tuple(range(1, k+1)), hybrid: (leaf,), leaf: ()}
        for i in range(1, k+1):
            g[i], g[k+i] = (hybrid, k+i), ()
        labels = {v: v for v in g if not g[v]}
        assert parameter(g) == 1
        rev = {(-v): tuple(-w for w in children) for v, children in g.items()}
        assert distance(g, labels, rev, {-v: a for v, a in labels.items()}) == 0
    star = {0: (1, 2, 3), 1: (), 2: (), 3: ()}
    binary = {0: (1, 4), 4: (2, 3), 1: (), 2: (), 3: ()}
    assert 2 * distance(star, {i:i for i in (1,2,3)}, binary, {i:i for i in (1,2,3)}) == 3
    print(f"{cases} DAGs, {cones} descendant graphs, {coded} threshold-one codes checked; "
          f"{len(oracle_to_code)} distinct oracle classes. Three unbounded-degree examples and one positive distance passed.")


if __name__ == "__main__":
    main()
