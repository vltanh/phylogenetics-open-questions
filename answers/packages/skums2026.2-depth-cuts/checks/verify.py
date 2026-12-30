"""Exact feasibility, separation and strict objective checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from depth_cuts import (balanced_subset_rhs, binary_child_matrix, cut_tree,
                         deepest_matching, deepest_odd_cut, negative_direction,
                         quadratic)


def scaled(levels):
    n = len(levels[0])
    return tuple(tuple(tuple(F(value,n*n) for value in row) for row in matrix)
                 for matrix in levels)


def block_matrix(n, split, within_small, within_large, between):
    return tuple(
        tuple(1 if i==j else within_small if i<split and j<split else
              within_large if i>=split and j>=split else between
              for j in range(n))
        for i in range(n)
    )


def exact_native_feasible(levels):
    """Check constraints (9)–(31) for deterministic depth K."""
    n = len(levels[0])
    depth = len(levels)-1
    z = F(1,2**depth)
    s = z*z
    assert n*z == 1
    assert levels[0] == tuple(tuple(s for _ in range(n)) for _ in range(n))
    assert negative_direction(((1,)+(z,)*n,)+tuple((z,)+row for row in levels[0])) is None
    assert negative_direction(((1,z),(z,s))) is None
    for k,mat in enumerate(levels):
        assert negative_direction(mat) is None
        for i in range(n):
            assert mat[i][i] == s
            assert sum(mat[i]) == F(1,2**k)*z
            for j in range(n):
                assert 0 <= mat[i][j] <= s
                if k < depth:
                    assert levels[k+1][i][j] <= mat[i][j]
                zij = levels[0][i][j]
                assert 2*z*z-z*z <= zij <= F(1,2)*z+z*z-z/2
                assert z-F(1,4) <= zij <= z


def cut_sum(matrix, subset):
    return sum(matrix[i][j] for i in subset for j in range(len(matrix)) if j not in subset)


def split_objective(levels, subset, unrooted):
    weights = [1]+[3*4**(k-1) for k in range(1,len(levels))]
    if unrooted:
        weights[:2] = [2,2]
    return 2*sum(w*cut_sum(matrix,subset) for w,matrix in zip(weights,levels))


def check_witnesses(stats):
    n = 8
    j = block_matrix(n,0,1,1,1)
    identity = block_matrix(n,0,0,0,0)
    haar = scaled((j,block_matrix(n,4,F(2,3),F(2,3),F(1,4)),
                   block_matrix(n,4,0,0,F(1,4)),identity))
    exact_native_feasible(haar)
    assert deepest_odd_cut(deepest_matching(haar[2],haar[3],3))[0] == 1
    h = binary_child_matrix(haar[1],haar[2])
    vector = (1,1,1,1,-1,-1,-1,-1)
    assert quadratic(h,vector) == -F(1,4)
    certificate = negative_direction(h)
    assert certificate is not None and quadratic(h,certificate) < 0
    stats["independent_cut_witnesses"] += 1

    blossom = scaled((j,block_matrix(n,3,1,F(3,5),F(1,5)),
                       block_matrix(n,3,F(1,2),F(1,4),0),identity))
    exact_native_feasible(blossom)
    for coarse,fine in zip(blossom,blossom[1:]):
        h = binary_child_matrix(coarse,fine)
        assert negative_direction(h) is None
        assert all(sum(row)==0 for row in h)
    matching = deepest_matching(blossom[2],blossom[3],3)
    assert deepest_odd_cut(matching)[0] == 0
    subset = frozenset((0,1,2))
    assert split_objective(blossom,subset,unrooted=True) == F(9,8)
    assert cut_sum(matching,subset) == 0
    repaired = F(2,64)*(2*15+2*3+12*1)
    assert repaired == F(3,2)
    stats["independent_cut_witnesses"] += 1
    return {"native_split_optimum": "9/8", "one_blossom_optimum": "3/2"}


def balanced_hierarchies(labels):
    if len(labels)==1:
        yield ((labels,),)
        return
    first,*rest = sorted(labels)
    for some in combinations(rest,len(labels)//2-1):
        left = frozenset((first,*some))
        right = labels-left
        for a in balanced_hierarchies(left):
            for b in balanced_hierarchies(right):
                yield ((labels,),)+tuple(x+y for x,y in zip(a,b))


def check_all_balanced(stats):
    n = 8
    taxa = frozenset(range(n))
    minima = {}
    for levels in balanced_hierarchies(taxa):
        stats["balanced_topologies"] += 1
        matrices = tuple(tuple(tuple(int(any(i in b and j in b for b in blocks))
                                     for j in range(n)) for i in range(n))
                         for blocks in levels)
        for coarse,fine in zip(matrices,matrices[1:]):
            assert negative_direction(binary_child_matrix(coarse,fine)) is None
        for size in range(n+1):
            for members in combinations(range(n),size):
                subset = frozenset(members)
                for k,mat in enumerate(matrices):
                    value = cut_sum(mat,subset)
                    assert value >= balanced_subset_rhs(n,k,size)
                    stats["balanced_subset_checks"] += 1
                    key = subset,k
                    minima[key] = min(value,minima.get(key,value))
    assert all(value == balanced_subset_rhs(n,k,len(subset))
               for (subset,k),value in minima.items())
    stats["attained_level_bounds"] = len(minima)


def check_cut_tree(stats):
    rng = Random(128770167)
    for n in range(2, 9):
        for _ in range(12):
            capacity = [[0]*n for _ in range(n)]
            for i, j in combinations(range(n), 2):
                capacity[i][j] = capacity[j][i] = F(rng.randrange(10), 3)
            tree = cut_tree(capacity)
            for source, sink, value in tree:
                reachable = {source}
                while True:
                    next_set = reachable | {
                        v for a, b, _ in tree if {a,b} != {source,sink}
                        for u, v in ((a,b), (b,a)) if u in reachable
                    }
                    if next_set == reachable:
                        break
                    reachable = next_set
                assert sink not in reachable
                assert cut_sum(capacity, reachable) == value
                brute = min(cut_sum(capacity, frozenset((source, *chosen)))
                            for k in range(n-1)
                            for chosen in combinations(set(range(n))-{source,sink},k))
                assert value == brute
                stats["cut_tree_fundamental_cuts"] += 1


def check_odd_separation(stats):
    rng = Random(8753560)
    for n in range(2,10):
        for case in range(35):
            data = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                data[i][j] = data[j][i] = rng.randrange(5)
            scale = max(1,max(map(sum,data))) + case%3
            matching = tuple(tuple(F(x,scale) for x in row) for row in data)
            d = tuple(sum(row) for row in matching)
            expected = min(len(s)-sum(d[i] for i in s)+cut_sum(matching,s)
                           for k in range(1,n+1,2)
                           for s in map(frozenset,combinations(range(n),k)))
            value,subset = deepest_odd_cut(matching)
            assert value == expected
            assert len(subset)%2 and len(subset)-sum(d[i] for i in subset)+cut_sum(
                matching,frozenset(subset)) == value
            stats["odd_cut_exhaustive_comparisons"] += 1


if __name__=="__main__":
    stats = Counter()
    witness = check_witnesses(stats)
    check_all_balanced(stats)
    check_cut_tree(stats)
    check_odd_separation(stats)
    print(json.dumps({"counts": dict(stats), "objective": witness},indent=2,sort_keys=True))
