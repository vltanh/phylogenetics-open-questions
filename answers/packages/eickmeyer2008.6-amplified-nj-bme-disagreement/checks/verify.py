"""Verify the local BME minimizer, the NJ margins and selected full lifts."""

from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations

BLOCK = (61, 85, 16, 95, 23, 37, 29, 23, 43, 53, 53,
         19, 75, 95, 89, 72, 20, 100, 32, 51, 34)
NJ_MASKS = {6, 9, 41, 80, 121}
BME_MASKS = {12, 14, 65, 97, 113}
PAIRS = tuple(combinations(range(7), 2))


@lru_cache(None)
def rooted_trees(mask):
    if mask.bit_count() == 1:
        return (mask.bit_length()-1,)
    left = (mask-1) & mask
    result = []
    while left:
        if left & (mask & -mask):
            result.extend((a,b) for a in rooted_trees(left) for b in rooted_trees(mask ^ left))
        left = (left-1) & mask
    return tuple(result)


def features(tree):
    if isinstance(tree, int):
        return {tree: 0}, {}, set(), 1 << tree
    left, paths_left, clades_left, mask_left = features(tree[0])
    right, paths_right, clades_right, mask_right = features(tree[1])
    depths = {i: d+1 for i,d in (left | right).items()}
    paths = paths_left | paths_right | {
        tuple(sorted((i,j))): a+b+1 for i,a in left.items() for j,b in right.items()
    }
    mask = mask_left | mask_right
    return depths, paths, clades_left | clades_right | {mask}, mask


def verify_block():
    ranked = []
    for tree in rooted_trees(127):
        _, paths, clusters, _ = features(tree)
        cost = sum(value*2**(6-paths[p]) for p,value in zip(PAIRS,BLOCK))
        ranked.append((cost, clusters - {127}))
    ranked.sort(key=lambda row: row[0])
    assert len(ranked) == 10395
    assert ranked[0] == (7108, BME_MASKS) and ranked[1][0] == 7110

    d = dict(zip(PAIRS, map(F, BLOCK)))
    active = list(range(7))
    clades = {i: 1 << i for i in active}
    thresholds = []
    for u in range(7, 13):
        def distance(i, j):
            return d[tuple(sorted((i,j)))] if i != j else F(0)

        rows = {i: sum(distance(i,j) for j in active) for i in active}
        ranking = sorted((distance(i,j), i, j) for i,j in combinations(active, 2))
        minimum, i, j = ranking[0]
        if len(ranking) > 1:
            assert minimum < ranking[1][0]
            thresholds.append(max(2+(rows[a]+rows[b]-rows[i]-rows[j])/(v-minimum)
                                  for v,a,b in ranking[1:]))
        clades[u] = clades[i] | clades[j]
        active.remove(i)
        active.remove(j)
        for a in active:
            d[a,u] = (distance(a,i)+distance(a,j))/2
        active.append(u)
    assert {clades[u] for u in range(7,12)} == NJ_MASKS and not NJ_MASKS & BME_MASKS
    assert thresholds == [F(27), F(48,5), F(319,89), F(9), F(3)]
    print('Seven-leaf block: all 10,395 BME trees and all five strict NJ thresholds verified')


def verify_cut_gap():
    for n in range(4, 7):
        anchor = n-1
        full = (1 << n)-1
        for tree in rooted_trees((1 << anchor)-1):
            depths, paths, clusters, root = features(tree)
            paths |= {(i,anchor): depth for i,depth in depths.items()}
            for A in range(1, 1 << anchor):
                if not 2 <= A.bit_count() <= n-2:
                    continue
                cost = sum(F(1,2**b) for (i,j),b in paths.items() if (A >> i ^ A >> j) & 1)
                assert (cost == 1) if A in clusters - {root} else (cost >= F(3,2))
    print('Exact split-penalty inequality checked on all binary trees through six leaves')


def canonical(A, n):
    other = ((1 << n)-1) ^ A
    return min(A,other)


def caterpillar(n):
    neighbors = [[] for _ in range(2*n-2)]
    graph_edges = [(n+i,n+i+1) for i in range(n-3)]
    graph_edges += [(0,n), (1,n), (n-2,2*n-3), (n-1,2*n-3)]
    graph_edges += [(i+1,n+i) for i in range(1,n-3)]
    for a,b in graph_edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    rows = []
    for leaf in range(n):
        distances = [None] * len(neighbors)
        distances[leaf] = 0
        stack = [leaf]
        while stack:
            v = stack.pop()
            for w in neighbors[v]:
                if distances[w] is None:
                    distances[w] = distances[v]+1
                    stack.append(w)
        rows.append(distances[:n])
    return rows


def neighbor_joining(matrix, reverse_ties=False):
    n = len(matrix)
    d = {(i,j): F(matrix[i][j]) for i,j in combinations(range(n), 2)}
    active = list(range(n))
    masks = {i: 1 << i for i in active}
    splits = set()
    for merged in range(n, 2*n-3):
        def distance(i, j):
            return d[tuple(sorted((i,j)))] if i != j else F(0)

        rows = {i: sum(distance(i,j) for j in active) for i in active}
        pairs = list(combinations(active, 2))
        if reverse_ties:
            pairs.reverse()
        a,b = min(pairs, key=lambda p: (len(active)-2)*distance(*p)-rows[p[0]]-rows[p[1]])
        active.remove(a)
        active.remove(b)
        for x in active:
            d[x,merged] = (distance(x,a)+distance(x,b)-distance(a,b))/2
        active.append(merged)
        masks[merged] = masks[a] | masks[b]
        splits.add(canonical(masks[merged], n))
    assert len(splits) == n-3
    return splits


def lift(matrix, selected):
    groups = []
    n = 0
    for i in range(len(matrix)):
        size = 7 if i in selected else 1
        groups.append(tuple(range(n,n+size)))
        n += size
    height = (n+4)*max(100, max(map(max,matrix)))
    output = [[0]*n for _ in range(n)]
    for i,g in enumerate(groups):
        if len(g) == 7:
            for (a,b),d in zip(combinations(g,2),BLOCK):
                output[a][b] = output[b][a] = d
        for j,h in enumerate(groups[:i]):
            for a in g:
                for b in h:
                    output[a][b] = output[b][a] = matrix[i][j]+2*height
    return output, groups


def lifted_splits(old, groups, local):
    n = sum(map(len,groups))
    group_masks = [sum(1 << a for a in group) for group in groups]
    result = {canonical(sum(g for i,g in enumerate(group_masks) if (S >> i) & 1),n) for S in old}
    for group, mask in zip(groups, group_masks):
        if len(group) != 7:
            continue
        result.add(canonical(mask,n))
        for A in local:
            result.add(canonical(sum(1 << a for i,a in enumerate(group) if (A >> i) & 1),n))
    assert len(result) == n-3
    return result


def verify_lifts():
    matrix = caterpillar(28)
    bme_splits = nj_splits = neighbor_joining(matrix)
    for selected in ({3,15}, {0,2,8}, {0}):
        old_rf = len(bme_splits ^ nj_splits)
        matrix, groups = lift(matrix, selected)
        nj_splits = lifted_splits(nj_splits, groups, NJ_MASKS)
        bme_splits = lifted_splits(bme_splits, groups, BME_MASKS)
        shift = max(map(max,matrix))+1
        metric = [[d + (shift if i != j else 0) for j,d in enumerate(row)] for i,row in enumerate(matrix)]
        assert all(metric[a][b]+metric[b][c]>metric[a][c]
                   for b in range(len(metric)) for a,c in combinations(range(len(metric)),2) if b not in (a,c))
        assert nj_splits == neighbor_joining(metric) == neighbor_joining(metric, reverse_ties=True)
        assert len(bme_splits ^ nj_splits) == old_rf+10*len(selected)
        print(f'{len(metric)} leaves: both exact NJ tie orders match the lift, full RF prediction {len(bme_splits ^ nj_splits)}')


if __name__ == '__main__':
    verify_block()
    verify_cut_gap()
    verify_lifts()
