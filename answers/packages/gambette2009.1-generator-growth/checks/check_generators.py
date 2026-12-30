"""Direct multigraph and matching checks by multiplicity-matrix isomorphism."""

import json
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations


def degrees(a):
    n = len(a)
    return [sum(a[u][v] for u in range(n)) for v in range(n)], list(map(sum, a))


def valid_generator(a, k):
    n = len(a)
    ins, outs = degrees(a)
    roots = [v for v in range(n) if ins[v] == 0 and outs[v] == 2]
    if len(roots) != 1:
        return False
    r = roots[0]
    if any(
        v != r and (ins[v], outs[v]) not in {(1, 2), (2, 0), (2, 1), (1, 0)}
        for v in range(n)
    ):
        return False
    if sum(x == 2 for x in ins) != k:
        return False
    todo = ins[:]
    queue = [v for v in range(n) if todo[v] == 0]
    seen = 0
    while queue:
        u = queue.pop()
        seen += 1
        for v, mult in enumerate(a[u]):
            if mult:
                todo[v] -= mult
                if todo[v] == 0:
                    queue.append(v)
    if seen != n:
        return False
    for cut in range(n):
        left = set(range(n)) - {cut}
        reached = {next(iter(left))} if left else set()
        queue = list(reached)
        while queue:
            u = queue.pop()
            for v in left - reached:
                if a[u][v] or a[v][u]:
                    reached.add(v)
                    queue.append(v)
        if reached != left:
            return False
    return True


def refined_colours(a, b):
    n = len(a)
    ia, oa = degrees(a)
    ib, ob = degrees(b)
    ca, cb = list(zip(ia, oa)), list(zip(ib, ob))
    for _ in range(2 * n + 2):
        table = {s: i for i, s in enumerate(sorted(set(ca + cb)))}
        ca, cb = [table[s] for s in ca], [table[s] for s in cb]
        if Counter(ca) != Counter(cb):
            return None
        old_count = len(set(ca + cb))

        def signatures(g, colours):
            return [
                (
                    colours[u],
                    tuple(sorted((colours[v], g[u][v]) for v in range(n) if g[u][v])),
                    tuple(sorted((colours[v], g[v][u]) for v in range(n) if g[v][u])),
                )
                for u in range(n)
            ]

        sa, sb = signatures(a, ca), signatures(b, cb)
        table = {s: i for i, s in enumerate(sorted(set(sa + sb)))}
        na, nb = [table[s] for s in sa], [table[s] for s in sb]
        if Counter(na) != Counter(nb):
            return None
        ca, cb = na, nb
        if len(table) == old_count:
            return ca, cb
    raise AssertionError("Colour refinement did not stabilize")


def isomorphic(a, b):
    if len(a) != len(b):
        return False
    colours = refined_colours(a, b)
    if colours is None:
        return False
    ca, cb = colours
    n = len(a)
    assigned, used = {}, set()

    def search():
        if len(assigned) == n:
            return True
        best = None
        for u in range(n):
            if u in assigned:
                continue
            candidates = [
                v
                for v in range(n)
                if v not in used
                and ca[u] == cb[v]
                and a[u][u] == b[v][v]
                and all(
                    a[u][x] == b[v][y] and a[x][u] == b[y][v]
                    for x, y in assigned.items()
                )
            ]
            if not candidates:
                return False
            if best is None or len(candidates) < len(best[1]):
                best = u, candidates
        u, candidates = best
        for v in candidates:
            assigned[u] = v
            used.add(v)
            if search():
                return True
            used.remove(v)
            del assigned[u]
        return False

    return search()


def matching(pi):
    k = len(pi)
    n = 3 * k - 1
    a = [[0] * n for _ in range(n)]

    def stem(side, i):
        return 1 + side * (k - 1) + i

    def sink(j):
        return 2 * k - 1 + j

    for side in range(2):
        a[0][stem(side, 0)] = 1
        for i in range(k - 2):
            a[stem(side, i)][stem(side, i + 1)] = 1
    for j in range(k):
        a[stem(0, min(j, k - 2))][sink(j)] = 1
        a[stem(1, min(pi[j], k - 2))][sink(j)] = 1
    return a


def eight_variants(pi):
    k = len(pi)
    inv = tuple(pi.index(i) for i in range(k))
    flip = tuple(range(k - 2)) + (k - 1, k - 2)
    identity = tuple(range(k))
    return {
        tuple(left[p[right[i]]] for i in range(k))
        for p in (pi, inv)
        for left in (identity, flip)
        for right in (identity, flip)
    }


def enumerate_source(k):
    """Enumerate topological multiplicity matrices up to isomorphism."""
    representatives, valid_matrices = [], 0
    for n in range(2, 3 * k):
        a = [[0] * n for _ in range(n)]

        def visit(row, a=a, n=n):
            nonlocal valid_matrices
            if row == n:
                if valid_generator(a, k):
                    valid_matrices += 1
                    if not any(isomorphic(a, b) for b in representatives):
                        representatives.append([r[:] for r in a])
                return
            if row and not any(a[v][row] for v in range(row)):
                return
            if max(degrees(a)[0]) > 2:
                return
            for degree in [2] if row == 0 else range(3):
                for destinations in combinations_with_replacement(
                    range(row + 1, n), degree
                ):
                    a[row] = [0] * n
                    for target in destinations:
                        a[row][target] += 1
                    visit(row + 1)
            a[row] = [0] * n

        visit(0)
    return {
        "k": k,
        "topological_matrices": valid_matrices,
        "source_isomorphism_classes": len(representatives),
    }


def main():
    source = [enumerate_source(k) for k in (1, 2, 3)]
    assert [r["source_isomorphism_classes"] for r in source] == [1, 4, 65]
    results = []
    for k in range(2, 7):
        groups = defaultdict(list)
        graphs = {}
        for pi in permutations(range(k)):
            graph = matching(pi)
            assert valid_generator(graph, k)
            ins, outs = degrees(graph)
            assert len(graph) == 3 * k - 1 and sum(outs) == 4 * k - 2
            assert all((a, b) != (1, 0) for a, b in zip(ins, outs))
            assert min(eight_variants(pi)) in eight_variants(pi)
            groups[min(eight_variants(pi))].append(pi)
            graphs[pi] = graph
        representatives = list(groups)
        for key, members in groups.items():
            assert len(members) <= 8
            assert set(members) == eight_variants(key)
            assert all(isomorphic(graphs[key], graphs[p]) for p in members)
        for i, a in enumerate(representatives):
            for b in representatives[i + 1 :]:
                assert not isomorphic(graphs[a], graphs[b])
        results.append(
            {
                "k": k,
                "permutations_checked": len(graphs),
                "isomorphism_classes": len(groups),
                "largest_fibre": max(map(len, groups.values())),
                "all_distinct_representative_pairs_checked": True,
            }
        )
    report = {
        "status": "passed",
        "source_enumeration": source,
        "matching_family": results,
        "method": "Generic directed multiplicity-matrix isomorphism, independent of eight-variant decision rule",
    }
    return report


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
