"""Exact full-tree quartet median via the vertices of the strict consensus.

Read one JSON array of input trees from stdin. A tree is a leaf number or a
pair of trees. Each input has the distinct leaves 0,...,n-1. Root position
and child order are ignored. Output one optimum, its score and total count.
"""
from functools import cache
from itertools import combinations
from math import comb, prod
import json
import sys


def masks(tree):
    """Taxon masks on one side of every edge of an edge-rooted tree."""
    sides = []
    def visit(node):
        if type(node) is int:
            if node < 0:
                raise ValueError("taxa must be nonnegative integers")
            leaves = 1 << node
        else:
            if not isinstance(node, (list, tuple)) or len(node) != 2:
                raise ValueError("expected a leaf number or a pair of subtrees")
            left, right = (visit(child) for child in node)
            if left & right:
                raise ValueError("repeated taxon")
            leaves = left | right
        sides.append(leaves)
        return leaves
    full = visit(tree)
    return full, {full ^ s if s & 1 else s for s in sides} - {0}


def distances(sides, n):
    return [[sum(bool(s & (1 << a)) != bool(s & (1 << b)) for s in sides)
             for b in range(n)] for a in range(n)]


def resolution(dist, quartet):
    a,b,c,d = quartet
    sums = [dist[a][b] + dist[c][d], dist[a][c] + dist[b][d],
            dist[a][d] + dist[b][c]]
    return sums.index(min(sums))


def local_dp(parts, tables):
    """parts[-1] points towards leaf 0; a traceback leaf indexes a child."""
    degree = len(parts)
    full = (1 << degree) - 1
    quartets = []
    resolved_mass = 0
    representatives = [(p & -p).bit_length() - 1 for p in parts]
    for Q in combinations(range(degree), 4):
        qtaxa = [representatives[i] for i in Q]
        mass = prod(parts[i].bit_count() for i in Q)
        resolved_mass += mass
        weights = [0,0,0]
        for dist in tables:
            weights[resolution(dist, qtaxa)] += mass
        a,b,c,d = Q
        for weight, (j,k,l) in zip(weights, ((b,c,d),(c,b,d),(d,b,c))):
            if weight:
                quartets.append((1<<a, 1<<j, 1<<k, 1<<l, weight))

    def tripartition(left, right):
        outside = full ^ (left | right)
        blocks = (left, right, outside)
        contribution = 0
        for a,b,c,d,w in quartets:
            for i, repeated in enumerate(blocks):
                first, second = blocks[(i+1)%3], blocks[(i+2)%3]
                if (a & repeated and b & repeated and
                    ((c & first and d & second) or (d & first and c & second))):
                    contribution += w
                elif (c & repeated and d & repeated and
                      ((a & first and b & second) or (b & first and a & second))):
                    contribution += w
        return contribution

    @cache
    def best(s):
        if s.bit_count() == 1:
            return 0, 1, s.bit_length()-1
        first = s & -s
        best_score, count, trace = -1, 0, None
        left = (s-1) & s
        while left:
            if left & first:
                right = s ^ left
                ls, lc, lt = best(left)
                rs, rc, rt = best(right)
                value = ls + rs + tripartition(left, right)
                if value > best_score:
                    best_score, count, trace = value, lc*rc, (lt, rt)
                elif value == best_score:
                    count += lc*rc
            left = (left-1) & s
        return best_score, count, trace

    score, count, tree = best((1 << (degree-1)) - 1)
    assert score % 2 == 0
    return resolved_mass, score//2, count, tree


def solve(profile):
    if not profile:
        raise ValueError("input profile is empty")
    annotated = [masks(t) for t in profile]
    full = annotated[0][0]
    n = full.bit_length()
    if n < 4 or full != (1 << n) - 1 or any(u != full for u,_ in annotated):
        raise ValueError("all trees must have the same taxa 0,...,n-1, n>=4")
    common = set.intersection(*(sides for _,sides in annotated))
    tables = [distances(sides,n) for _,sides in annotated]
    root = full ^ 1
    children = {cluster: [] for cluster in common}
    for x in common - {root}:
        superset = min((y for y in common if y != x and y & x == x), key=int.bit_count)
        children[superset].append(x)

    built = {}
    count = 1
    score = len(profile)*comb(n,4)
    degree_bound = 3
    for x in sorted(common, key=int.bit_count):
        if x.bit_count() == 1:
            built[x] = x.bit_length()-1
            continue
        parts = sorted(children[x]) + [full ^ x]
        degree_bound = max(degree_bound, len(parts))
        mass, optimal, multiplicity, local = local_dp(parts, tables)
        score += optimal - len(profile)*mass
        count *= multiplicity
        def expand(node):
            if isinstance(node, int):
                return built[parts[node]]
            return tuple(expand(y) for y in node)
        built[x] = expand(local)
    return {"tree":(0,built[root]),"score":score,"optima":count,"maximum_degree":degree_bound}


if __name__ == "__main__":
    profile = json.load(sys.stdin)
    if not isinstance(profile, list):
        raise SystemExit("expected a JSON array of input trees")
    print(json.dumps(solve(profile)))
