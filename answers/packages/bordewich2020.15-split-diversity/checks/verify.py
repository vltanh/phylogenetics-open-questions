"""Run with Python 3 and NetworkX. All weights in the checks are integers."""
import itertools as it
import random
from collections import Counter
import networkx as nx


def score(selection, sides, weights):
    return sum(w for side, w in zip(sides, weights) if selection & side and selection - side)


def exhaustive(n, k, sides, weights):
    return max(score(set(z), sides, weights) for z in it.combinations(range(n), k))


def order_opt(n, k, sides, weights):
    """Retain the selected taxa for a directly checkable predecessor certificate."""
    all_taxa = set(range(n))
    answer = None
    for a in range(n):
        order = list(range(a + 1, n)) + list(range(a))
        rank = {x: j for j, x in enumerate(order, 1)}
        rows = [sorted(rank[x] for x in (all_taxa - side if a in side else side)) for side in sides]
        intervals = {t for t, row in enumerate(rows) if row[-1] - row[0] + 1 == len(row)}
        exceptional = set(range(len(rows))) - intervals
        states = {(1, 0, frozenset()): (0, (a,))}
        for j, x in enumerate(order, 1):
            live = {t for t in exceptional if rows[t][0] <= j < rows[t][-1]}
            at_j = {t for t in exceptional if j in rows[t]}
            future = {}
            for (used, last, hits), (value, chosen) in states.items():
                skip_key = (used, last, hits & live)
                future[skip_key] = max(future.get(skip_key, (-1, ())), (value, chosen))
                if used == k:
                    continue
                gain = sum(weights[t] for t in intervals if last < rows[t][0] <= j <= rows[t][-1])
                gain += sum(weights[t] for t in at_j - hits)
                key = (used + 1, j, (hits | at_j) & live)
                future[key] = max(future.get(key, (-1, ())), (value + gain, chosen + (x,)))
            states = future
        local = max(result for key, result in states.items() if key[0] == k)
        assert score(set(local[1]), sides, weights) == local[0]
        answer = local if answer is None else max(answer, local)
    return answer[0]


def orientation(n, sides):
    taxa = set(range(n))
    away = [taxa - s if 0 in s else s for s in sides]
    for size in range(3):
        for flips in it.combinations(range(len(sides)), size):
            oriented = [taxa - s if i in flips else s for i, s in enumerate(away)]
            if all(sum(x in s for s in oriented) <= 2 for x in taxa):
                return oriented
    return None


def match_cover(items, weights, limit):
    graph = nx.Graph()
    real = set()
    for x, row in items.items():
        for u in row:
            real.add(u)
            graph.add_edge(2*u, 2*u+1, weight=weights[u], representative=x)
        if len(row) == 2:
            u, v = row
            graph.add_edge(2*u, 2*v, weight=weights[u]+weights[v], representative=x)
    size = len(graph)
    best = (0, set())
    for j in range(1, min(limit, size//2) + 1):
        padded = graph.copy()
        for t in range(1, size-2*j+1):
            for u in graph:
                padded.add_edge(-t, u, weight=0)
        matching = nx.max_weight_matching(padded, maxcardinality=True)
        if len(matching)*2 != len(padded):
            continue
        edges = [graph[u][v] for u, v in matching if u >= 0 and v >= 0]
        value = sum(edge['weight'] for edge in edges)
        if value > best[0]:
            best = value, {edge['representative'] for edge in edges}
    return best[1]


def sparse_opt(n, k, sides, weights):
    taxa = set(range(n))
    sides = orientation(n, sides)
    if sides is None:
        return None
    best = -1
    for a in sorted(taxa):
        special = [i for i,s in enumerate(sides) if a in s]
        for witnesses in it.product(*([None, *sorted(taxa-sides[i])] for i in special)):
            forced = {a} | {x for x in witnesses if x is not None}
            if len(forced) > k:
                continue
            ordinary = [i for i,s in enumerate(sides) if i not in special and not s & forced]
            items = {x:tuple(i for i in ordinary if x in sides[i]) for x in taxa-forced}
            chosen = forced | match_cover(items, weights, k-len(forced))
            chosen.update(sorted(taxa-chosen)[:k-len(chosen)])
            assert len(chosen) == k
            best = max(best, score(chosen, sides, weights))
    return best


def weak(n, sides):
    for quartet in it.combinations(range(n), 4):
        q = set(quartet)
        pairs = {frozenset((q-s if quartet[0] in s else q&s)) for s in sides if len(q&s) == 2}
        if len(pairs) == 3:
            return False
    return True


def main():
    rng = random.Random(192)
    totals = Counter()
    for n in [4,5,6,7]:
        away = [set(c) for i in range(1,n) for c in it.combinations(range(1,n),i)]
        all_inputs = (it.chain.from_iterable(it.combinations(away,i) for i in range(len(away)+1))
                      if n==4 else (rng.sample(away,rng.randrange(len(away)+1)) for _ in range(24)))
        for sides in all_inputs:
            weights = [rng.randint(1,8) for s in sides]
            for k in range(1,n+1):
                truth = exhaustive(n,k,sides,weights)
                assert order_opt(n,k,sides,weights) == truth
                totals['ordered optimizations'] += 1
                if n==4 or k==3:
                    candidate = sparse_opt(n,k,sides,weights)
                    if candidate is not None:
                        assert candidate == truth
                        totals['sparse optimizations'] += 1
    for _ in range(60):
        n, m = 7, rng.randint(3,7)
        incidence = [rng.sample(range(m),rng.randrange(3)) for x in range(n)]
        sides = [{x for x,row in enumerate(incidence) if i in row} for i in range(m)]
        sides = [s for s in sides if 0 < len(s) < n]
        weights = [rng.randint(1,10) for s in sides]
        k = rng.randrange(2,n)
        assert sparse_opt(n,k,sides,weights) == exhaustive(n,k,sides,weights)
        totals['sparse optimizations'] += 1
    edges = list(it.combinations(range(5),2))
    for bits in range(1<<len(edges)):
        g = nx.Graph()
        g.add_nodes_from(range(5))
        g.add_edges_from(e for i,e in enumerate(edges) if bits & (1<<i))
        assert weak(5,[set(e) for e in g.edges]) == (max(dict(g.degree).values())<=2 and not any(nx.triangles(g).values()))
        totals['edge-side graph tests'] += 1
        graph_edges = list(g.edges)
        stars = [{j for j,e in enumerate(graph_edges) if v in e} for v in g if g.degree[v]]
        assert weak(len(graph_edges)+1,stars) == (not any(nx.triangles(g).values()))
        totals['graph-star parity tests'] += 1
    triples = list(map(set,it.combinations(range(6),3)))
    for _ in range(100):
        family = rng.sample(triples,rng.randrange(2,len(triples)+1))
        sides = [{j for j,t in enumerate(family) if u in t} for u in range(6)]
        assert (exhaustive(len(family)+1,2,sides,[1]*6)==6) == any(not a&b for a,b in it.combinations(family,2))
        totals['exact-cover reductions'] += 1
    print(dict(totals))


if __name__ == '__main__':
    main()
