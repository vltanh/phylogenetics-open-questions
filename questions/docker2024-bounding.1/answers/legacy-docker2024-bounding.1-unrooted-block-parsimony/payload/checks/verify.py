"""Independent exact finite checks; not a substitute for the uniform proofs."""
from itertools import combinations, product
import json
import random
from solver import edge, spanning_tree, edge_blocks, level, tree_parsimony, approximate, binary_ladder, fan


def connected(vertices, edges):
    try:
        spanning_tree(vertices, edges)
        return True
    except ValueError:
        return False


def trees(vertices, edges):
    for es in combinations(sorted(edges), len(vertices)-1):
        if connected(vertices, es):
            yield set(es)


def brute(vertices, edges, allowed, states):
    vs = sorted(vertices)
    return min(sum(x[u] != x[v] for u, v in edges)
               for values in product(*(allowed.get(v, states) for v in vs))
               for x in [dict(zip(vs, values))])


def run():
    rng = random.Random(24051350)
    counts = dict(graphs=0, spanning_trees=0, block_restrictions=0,
                  ambiguity_instances=0, dynamic_program_comparisons=0,
                  coloring_transfers=0, sharp_binary=0, sharp_fan=0)
    for n in range(2, 7):
        vertices = set(range(n))
        all_edges = list(combinations(range(n), 2))
        for _ in range(9):
            edges = {edge(v, rng.randrange(v)) for v in range(1, n)}
            rest = sorted(set(all_edges)-edges)
            edges.update(rng.sample(rest, min(len(rest), rng.randrange(3))))
            ss = list(trees(vertices, edges))
            bs = edge_blocks(vertices, edges)
            k = level(vertices, edges)
            assert set().union(*bs) == edges
            assert sum(map(len, bs)) == len(edges)
            counts['graphs'] += 1
            counts['spanning_trees'] += len(ss)
            for t in ss:
                for b in bs:
                    vb = {v for e in b for v in e}
                    assert len(t & b) == len(vb)-1 and connected(vb, t & b)
                    counts['block_restrictions'] += 1
            for states in [(0, 1), (0, 1, 2)]:
                for _ in range(5):
                    allowed = {v: {a for a in states if rng.randrange(2)} or {rng.choice(states)} for v in vertices}
                    values = []
                    for t in ss:
                        p, assignment = tree_parsimony(vertices, t, allowed, states)
                        assert p == brute(vertices, t, allowed, states)
                        counts['dynamic_program_comparisons'] += 1
                        values.append(p)
                    assert max(values) <= (k+1)*min(values)
                    result = approximate(vertices, edges, [allowed], states)
                    assert result['lower'] <= min(values) <= result['upper']
                    counts['ambiguity_instances'] += 1
            # Test the stronger coloring-level statement, without minimizing.
            for _ in range(5):
                color = {v: rng.randrange(3) for v in vertices}
                for s in ss:
                    t = rng.choice(ss)
                    total_bound = 0
                    for b in bs:
                        old = sum(color[u] != color[v] for u, v in s & b)
                        new = sum(color[u] != color[v] for u, v in t & b)
                        d = len((t-s)&b)
                        assert new <= old+d
                        assert new <= (d+1)*old
                        total_bound += (d+1)*old
                    assert sum(color[u] != color[v] for u, v in t) <= total_bound
                    counts['coloring_transfers'] += 1
    for k in range(1, 13):
        vertices, edges, allowed, good, bad = binary_ladder(k)
        degree = {v: sum(v in e for e in edges) for v in vertices}
        assert all(d in (1, 3) for d in degree.values())
        assert {v for v, d in degree.items() if d == 1} == set(allowed)
        assert len(vertices) == 6*k+2 and len(edges) == 7*k+1
        assert level(vertices, edges) == k
        assert len(good) == len(bad) == len(vertices)-1
        assert tree_parsimony(vertices, good, allowed, (0, 1))[0] == 1
        assert tree_parsimony(vertices, bad, allowed, (0, 1))[0] == k+1
        counts['sharp_binary'] += 1
    for q in range(1, 14):
        vertices, edges, allowed, good, bad = fan(q)
        assert len(vertices) == 3*q+2 and len(edges) == 4*q
        assert len(good) == len(bad) == len(vertices)-1
        assert level(vertices, edges) == max(q-1, 0)
        assert tree_parsimony(vertices, good, allowed, (0, 1))[0] == 1
        assert tree_parsimony(vertices, bad, allowed, (0, 1))[0] == q
        counts['sharp_fan'] += 1
    print(json.dumps(counts, sort_keys=True, indent=2))
    return counts

if __name__ == '__main__':
    run()
