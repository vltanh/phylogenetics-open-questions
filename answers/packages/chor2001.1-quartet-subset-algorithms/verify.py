"""Check both quartet optimizers against exhaustive unrooted trees and a distance oracle."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re
from itertools import combinations, product
from random import Random

from quartets import class_tables, compile_votes, conflict_edges, find_core, sparse_core, max_convolution, solve, solve_conditioned, subsets


def refinements(tree, new_leaf):
    yield tree, new_leaf
    if isinstance(tree, tuple):
        left, right = tree
        for t in refinements(left, new_leaf):
            yield t, right
        for t in refinements(right, new_leaf):
            yield left, t


def trees(n):
    start = [1]
    for v in range(2, n):
        start = [u for t in start for u in refinements(t, v)]
    return [(0, t) for t in start]


def score(tree, votes):
    paths = {}
    def visit(node, path):
        if isinstance(node, int):
            paths[node] = path
        else:
            visit(node[0], path + '0')
            visit(node[1], path + '1')
    visit(tree, '')
    def dist(x, y):
        a, b = paths[x], paths[y]
        j = next((k for k, (u, v) in enumerate(zip(a, b)) if u != v), min(len(a), len(b)))
        return len(a) + len(b) - 2*j
    return sum(w for a, b, c, d, w in votes if dist(a,b)+dist(c,d) < dist(a,c)+dist(b,d))


def verify_trade():
    """Read the manuscript masks and score the corresponding trees by distances."""
    text = Path(__file__).with_name("paper.tex").read_text()
    table = text.split("Positive & Negative & Positive & Negative", 1)[1].split("bottomrule", 1)[0]
    sides = [[], []]
    for line in table.splitlines():
        for j, match in enumerate(re.findall(r"\((\d+),(\d+),(\d+)\)", line)):
            sides[j % 2].append(tuple(map(int, match)))
    assert [len(t) for t in sides] == [11, 11]
    assert Counter(x for t in sides[0] for x in t) == Counter(x for t in sides[1] for x in t)
    def masks(tree):
        result = set()
        def visit(t):
            if isinstance(t, int):
                return 1 << t
            a = visit(t[0]) | visit(t[1])
            if 2 <= a.bit_count() <= 4:
                result.add(min(a, 63-a))
            return a
        visit(tree)
        return tuple(sorted(result))
    lookup = {masks(t): t for t in trees(6)}
    assert len(lookup) == 105
    for a,b,c,d in combinations(range(6), 4):
        for q in [(a,b,c,d),(a,c,b,d),(a,d,b,c)]:
            values = [sum(score(lookup[t], [(*q,1)]) for t in side) for side in sides]
            expected = {(0,1,2,3):3,(0,2,1,3):-3}.get(q, 0)
            assert values[0]-values[1] == expected
    print("22 manuscript trees realize the signed counts on every split and all 45 quartets")


def validate():
    rng = Random(311)
    for k in range(6):
        for _ in range(12):
            f = [rng.choice([None,-4,0,1,7]) for _ in range(1 << k)]
            g = [rng.choice([None,-3,0,2,5]) for _ in range(1 << k)]
            simple = [max((f[a]+g[s^a] for a in subsets(s)
                           if f[a] is not None and g[s^a] is not None), default=None)
                      for s in range(1 << k)]
            assert max_convolution(f, g, k) == simple
    print("72 signed max-plus convolutions agree on every output subset")

    for n in (4, 5, 6, 7):
        cores = [tuple(range(2)), tuple(range(3))]
        all_trees = trees(n)
        assert len(all_trees) == {4:3,5:15,6:105,7:945}[n]
        for rep in range(6):
            unrestricted = []
            for a,b,c,d in combinations(range(n), 4):
                for i,j,k,l in [(a,b,c,d),(a,c,b,d),(a,d,b,c)]:
                    if rng.randrange(3):
                        unrestricted.append((i,j,k,l,Fraction(rng.randrange(-2,5), rep % 3 + 1)))
            edges = conflict_edges(n, unrestricted)
            cover = set(sparse_core(n, unrestricted))
            assert all(u in cover or v in cover for u, v in edges)
            assert (n-len(cover))*(n+2*len(edges)) >= n*n
            assert len(edges) <= 4*len(unrestricted)
            best, witness = solve(n, unrestricted)
            assert best == score(witness, unrestricted) == max(score(t, unrestricted) for t in all_trees)
            core = cores[rep % 2]
            constrained = []
            for q in combinations(range(n),4):
                free = [x for x in q if x not in core]
                if len(free) > 2:
                    continue
                a,b,c,d = q
                if len(free) == 2:
                    a,b = free
                    c,d = [v for v in q if v in core]
                    align, cross = rng.randrange(-2,5), rng.randrange(-2,5)
                    constrained += [(a,b,c,d,align),(a,c,b,d,cross),(a,d,b,c,cross)]
                else:
                    constrained += [(a,b,c,d,rng.randrange(-2,5)),(a,c,b,d,rng.randrange(-2,5))]
            found = find_core(n, constrained, len(core))
            assert found is not None
            best, witness = solve_conditioned(n, constrained, found)
            assert best == score(witness, constrained) == max(score(t, constrained) for t in all_trees)
        print(f"n={n}: 12 optimizer trials agree with all {len(all_trees)} unrooted trees")
    assert find_core(4, [(0,1,2,3,2), (0,2,1,3,2), (0,3,1,2,2)], 0) == ()
    assert find_core(4, [(0,1,2,3,1)], 1) is None
    assert find_core(4, [(0,1,2,3,1)], 2) in ((0,1), (2,3))
    bad = [(0,2,1,3,1)]
    try:
        class_tables(compile_votes(4,bad), [2,3], {0:0,1:1})
    except ValueError:
        pass
    else:
        raise AssertionError("an asymmetric crossed pair passed the kernel test")


if __name__ == "__main__":
    validate()
    verify_trade()
