#!/usr/bin/env python3
"""Exact independent checks: actual graph trees, not the Lean cherry predicate.

Python standard library only. Enumerates all labelled binary trees by leaf
insertion, then extracts quartets from graph distances. No random testing.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import json

PROFILES = (
    (0, 1, 2, 1, 0), (0, 2, 1, 0, 1), (1, 0, 1, 2, 0),
    (1, 2, 0, 1, 2), (2, 0, 2, 0, 2), (2, 1, 0, 2, 1),
)
WITNESS_A = (0,1,2,2,0,0,2,0,1,2,0,2,2,1,1)
WITNESS_B = (0,2,2,2,0,0,0,0,1,2,2,2,2,1,1)
OPTIMUM_A = (2,2,2,2,0,1,2,0,1,1,0,0,0,1,1)
OPTIMUM_B = (0,2,0,2,0,1,2,0,1,1,2,0,1,1,1)


def all_trees(n):
    """Unique leaf-insertion enumeration; removing the last leaf is inverse."""
    result = [{0: {-1}, 1: {-1}, 2: {-1}, -1: {0, 1, 2}}]
    for leaf in range(3, n):
        next_trees = []
        for tree in result:
            internal = min(tree) - 1
            edges = [(a, b) for a in tree for b in tree[a] if a < b]
            for a, b in edges:
                new = {v: set(neighbors) for v, neighbors in tree.items()}
                new[a].remove(b)
                new[b].remove(a)
                new[a].add(internal)
                new[b].add(internal)
                new[internal] = {a, b, leaf}
                new[leaf] = {internal}
                next_trees.append(new)
        result = next_trees
    return result


def distances(tree, n):
    result = {}
    for a in range(n):
        queue = [(a, None, 0)]
        while queue:
            v, parent, distance = queue.pop()
            if v >= 0:
                result[a, v] = distance
            queue.extend((u, v, distance + 1) for u in tree[v] if u != parent)
    return result


def graph_signature(tree, n):
    d = distances(tree, n)
    result = []
    for a, b, c, e in combinations(range(n), 4):
        values = (d[a,b]+d[c,e], d[a,c]+d[b,e], d[a,e]+d[b,c])
        assert values.count(min(values)) == 1
        result.append(values.index(min(values)))
    return tuple(result)


def quartet_pairs(q, r):
    a, b, c, d = q
    return (((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c)))[r]


def pair_summary(n, system):
    pairs = tuple(combinations(range(n), 2))
    result = dict.fromkeys(pairs, 0)
    for q, r in zip(combinations(range(n), 4), system):
        same = quartet_pairs(q, r)
        for pair in combinations(q, 2):
            if pair not in same:
                result[pair] += 1
    return tuple(result[p] for p in pairs)


def score(system, tree_signature):
    return sum(a == b for a, b in zip(system, tree_signature))


def coded_signature6(shape, rank):
    """Independent reproduction of the finite shape encoding used in Lean."""
    result = []
    for q in combinations(range(6), 4):
        displayed = []
        for r in range(3):
            (a,b),(c,d) = quartet_pairs(q,r)
            a,b,c,d = (rank[x] for x in (a,b,c,d))
            if shape:
                yes = max(a,b) < min(c,d) or max(c,d) < min(a,b)
            else:
                yes = a//2 == b//2 or c//2 == d//2
            if yes:
                displayed.append(r)
        assert len(displayed) == 1
        result.append(displayed[0])
    return tuple(result)


def verify():
    trees5 = [graph_signature(t,5) for t in all_trees(5)]
    trees6 = [graph_signature(t,6) for t in all_trees(6)]
    assert len(set(trees5)) == len(trees5) == 15
    assert len(set(trees6)) == len(trees6) == 105
    fiber = [s for s in product(range(3), repeat=5)
             if pair_summary(5,s) == (2,)*10]
    assert set(fiber) == set(PROFILES)
    table5 = [[score(s,t) for t in trees5] for s in PROFILES]
    assert all(Counter(row) == {1: 5, 2: 10} for row in table5)
    assert all(Counter(col) == {1: 2, 2: 4} for col in zip(*table5))
    for s in PROFILES:
        counts = Counter(pair for q,r in zip(combinations(range(5),4),s)
                         for pair in quartet_pairs(q,r))
        assert counts == dict.fromkeys(combinations(range(5),2),1)
    # Match the two-cherry model on every actual five-taxon graph.
    for tree in all_trees(5):
        cherries = {tuple(sorted((a,b))) for a,b in combinations(range(5),2)
                    if tree[a] == tree[b]}
        assert len(cherries) == 2
        for s in PROFILES:
            via_cherries = sum(bool(cherries.intersection(quartet_pairs(q,r)))
                               for q,r in zip(combinations(range(5),4),s))
            assert via_cherries == score(s,graph_signature(tree,5))
    # The internal-star/path encoding covers precisely all 105 graph topologies.
    coded = {coded_signature6(shape,p) for shape in (False,True)
             for p in permutations(range(6))}
    assert coded == set(trees6)
    assert pair_summary(6,WITNESS_A) == pair_summary(6,WITNESS_B)
    a_scores = [score(WITNESS_A,t) for t in trees6]
    b_scores = [score(WITNESS_B,t) for t in trees6]
    assert max(a_scores) == max(b_scores) == 9
    assert [t for t,s in zip(trees6,a_scores) if s==9] == [OPTIMUM_A]
    assert [t for t,s in zip(trees6,b_scores) if s==9] == [OPTIMUM_B]
    assert OPTIMUM_A != OPTIMUM_B
    assert score(WITNESS_A, OPTIMUM_B) == score(WITNESS_B, OPTIMUM_A) == 8
    assert max(a + b for a, b in zip(a_scores, b_scores)) == 17
    assert all(min(a,b) <= 8 for a,b in zip(a_scores,b_scores))
    # Verify the local trade without any background quartet assumptions.
    left = (((0,2),(1,4)), ((0,4),(2,3)), ((1,2),(3,4)))
    right = (((0,4),(1,2)), ((0,2),(3,4)), ((1,4),(2,3)))
    for n in range(5,13):
        for x,y in combinations(range(n),2):
            def value(q):
                u,v=q
                return int((x in u and y in v) or (y in u and x in v))
            assert sum(map(value,left)) == sum(map(value,right))
    # Below five taxa the complete quartet summary determines the input.
    assert len({pair_summary(4,(r,)) for r in range(3)}) == 3
    report = {
        "status":"PASS", "five_taxon_graph_topologies":15,
        "six_taxon_graph_topologies":105, "complete_five_inputs_enumerated":243,
        "constant_fiber_size":6,
        "five_row_histogram":{"1":5,"2":10},
        "five_column_histogram":{"1":2,"2":4},
        "six_shape_permutation_codes":1440,
        "six_optimum_A":9, "six_optimum_B":9,
        "six_unique_optima":True,
        "six_score_histogram_A":dict(sorted(Counter(a_scores).items())),
        "six_score_histogram_B":dict(sorted(Counter(b_scores).items())),
        "six_separation_vector":list(pair_summary(6,WITNESS_A)),
        "witness_pair_max_score_sum":max(a+b for a,b in zip(a_scores,b_scores)),
        "cross_scores":[score(WITNESS_A,OPTIMUM_B),score(WITNESS_B,OPTIMUM_A)],
    }
    destination = Path(__file__).with_name("verification.json")
    destination.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    verify()
