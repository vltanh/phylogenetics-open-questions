#!/usr/bin/env python3
"""Independent literal-tree and direct 3-matching checks; standard library only."""
import importlib.util
import itertools as it
import json
import random
import sys
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from triplet_distance import Tree, compare, compare_rook, parse_newick, _three_matching6


def partitions(items):
    if not items:
        yield ()
        return
    a, *tail = items
    for p in partitions(tail):
        yield ((a,),) + p
        for i in range(len(p)):
            yield p[:i] + (tuple(sorted((a,) + p[i])),) + p[i+1:]


@lru_cache(None)
def all_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    for part in partitions(labels):
        if len(part) >= 2:
            out.extend(it.product(*(all_trees(tuple(b)) for b in part)))
    return tuple(out)


def as_tree(t):
    parent, leaves = [], {}
    def visit(x, p):
        if isinstance(x, int):
            leaves[str(x)] = p
        else:
            u = len(parent)
            parent.append(p)
            for child in x:
                visit(child, u)
    visit(t, -1)
    return Tree(parent, leaves)


def triple_states(t):
    # Enumerate graph ancestor chains; do not use moment or matching formulas.
    paths = {}
    for leaf, p in t.leaves.items():
        chain = []
        while p >= 0:
            chain.append(p)
            p = t.parent[p]
        paths[leaf] = tuple(reversed(chain))
    def lca_depth(a, b):
        k = 0
        for x, y in zip(paths[a], paths[b]):
            if x != y:
                break
            k += 1
        return k
    result = {}
    for triple in it.combinations(sorted(t.leaves), 3):
        a,b,c = triple
        pairs = [(a,b),(a,c),(b,c)]
        depths = [lca_depth(*p) for p in pairs]
        result[triple] = None if len(set(depths)) == 1 else pairs[depths.index(max(depths))]
    return result


def direct(t1, t2, weights):
    s1, s2 = triple_states(t1), triple_states(t2)
    counts = dict(same_resolved=0, both_fan=0, conflicting_resolved=0,
                  only_first_resolved=0, only_second_resolved=0)
    for triple, x in s1.items():
        y = s2[triple]
        w = 1
        for a in triple:
            w *= weights[a]
        if x is None and y is None:
            key = 'both_fan'
        elif x is None:
            key = 'only_second_resolved'
        elif y is None:
            key = 'only_first_resolved'
        elif x == y:
            key = 'same_resolved'
        else:
            key = 'conflicting_resolved'
        counts[key] += w
    counts['total_weight'] = sum(counts.values())
    counts['distance'] = counts['total_weight'] - counts['same_resolved'] - counts['both_fan']
    return counts


def matching_test(rng):
    for _ in range(500):
        a,b = rng.randrange(1,7),rng.randrange(1,7)
        m = [[rng.randrange(6) for _ in range(b)] for _ in range(a)]
        rows = [sum(r) for r in m]
        cols = [sum(m[i][j] for i in range(a)) for j in range(b)]
        args = [sum(rows),sum(r*r for r in rows),sum(r**3 for r in rows),
                sum(c*c for c in cols),sum(c**3 for c in cols),
                sum(x*x for r in m for x in r),sum(x**3 for r in m for x in r),
                sum(m[i][j]*rows[i]*cols[j] for i in range(a) for j in range(b)),
                sum(m[i][j]**2*rows[i] for i in range(a) for j in range(b)),
                sum(m[i][j]**2*cols[j] for i in range(a) for j in range(b))]
        brute = 0
        for rr in it.combinations(range(a),3):
            for cc in it.permutations(range(b),3):
                brute += m[rr[0]][cc[0]]*m[rr[1]][cc[1]]*m[rr[2]][cc[2]]
        assert _three_matching6(*args) == 6*brute


def random_tree(n, rng):
    clusters = list(range(n))
    while len(clusters) > 1:
        rng.shuffle(clusters)
        k = rng.randrange(2, min(6,len(clusters))+1)
        clusters = [tuple(clusters[:k])] + clusters[k:]
    return as_tree(clusters[0])


def run():
    rng = random.Random(20261129)
    matching_test(rng)
    pairs, tree_counts = 0, {}
    for n in range(2,6):
        trees = list(map(as_tree,all_trees(tuple(range(n)))))
        tree_counts[n] = len(trees)
        for t1 in trees:
            for t2 in trees:
                weights = dict.fromkeys(t1.leaves,1)
                got, want = compare(t1,t2,weights),direct(t1,t2,weights)
                assert all(got[k] == v for k,v in want.items()), (t1,t2,got,want)
                pairs += 1
    weighted = 0
    for _ in range(350):
        n = rng.randrange(2,19)
        t1,t2 = random_tree(n,rng),random_tree(n,rng)
        weights = {x:rng.randrange(6) for x in t1.leaves}
        got,want = compare(t1,t2,weights),direct(t1,t2,weights)
        assert all(got[k] == v for k,v in want.items()), (t1,t2,got,want)
        alternative = compare_rook(t1,t2,weights)
        assert all(alternative[k] == v for k,v in want.items())
        weighted += 1
    examples = ["((a,b),c,d);", "((a:1,b:2)'inner label':3,c:4,d:5)root;",
                "('a taxon','b''quote',c);", "(a,b,c,d);"]
    for text in examples:
        t = parse_newick(text)
        assert compare(t,t)['distance'] == 0
    # Many leaf children must not create a quadratic all-child loop.
    n = 100000
    star = Tree([-1], {str(i):0 for i in range(n)})
    large = compare(star,star)
    assert large['distance'] == 0 and large['internal_loop_steps'] == 3
    report = dict(tree_counts=tree_counts, exhaustive_tree_pairs=pairs,
                  weighted_random_pairs=weighted, arbitrary_matching_matrices=500,
                  large_star_leaves=n, large_star_internal_loop_steps=3,
                  check_scope="exact implementation checks")
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    run()
