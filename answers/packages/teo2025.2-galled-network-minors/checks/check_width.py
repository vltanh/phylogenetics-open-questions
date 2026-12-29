"""Small independent cases for bags, hybrid cuts and partial moralization."""
from collections import defaultdict
from functools import cache
from itertools import combinations

from verify import construct, reachable


def treewidth(vertices, edges):
    """Exact elimination with fill, using a memoized recurrence on live vertices."""
    index = {v: i for i, v in enumerate(vertices)}
    initial = [0] * len(vertices)
    for x, y in edges:
        i, j = index[x], index[y]
        if i != j:
            initial[i] |= 1 << j
            initial[j] |= 1 << i

    @cache
    def eliminate(live, rows):
        if not live:
            return 0
        best = live.bit_count() - 1
        for i, row in enumerate(rows):
            if not live & (1 << i) or row.bit_count() >= best:
                continue
            remaining = live ^ (1 << i)
            new = [0] * len(rows)
            for j, neighbors in enumerate(rows):
                if not remaining & (1 << j):
                    continue
                if row & (1 << j):
                    neighbors |= row & ~(1 << j)
                new[j] = neighbors & remaining
            best = min(best, max(row.bit_count(), eliminate(remaining, tuple(new))))
            if row.bit_count() <= 1:
                break
        return best

    return eliminate((1 << len(index))-1, tuple(initial))


def binary_dags(n):
    """Generate every topologically indexed binary network on n vertices."""
    def extend(slots, arcs):
        v = len(slots)
        if v == n:
            if not sum(slots):
                yield arcs
            return
        if not sum(slots) or sum(slots) > 2*(n-v):
            return
        available = [i for i, k in enumerate(slots) if k]
        for indegree, outdegree in ((1, 0), (1, 2), (2, 1)):
            for parents in combinations(available, indegree):
                new = slots + [outdegree]
                for i in parents:
                    new[i] -= 1
                yield from extend(new, arcs | {(i, v) for i in parents})

    yield from extend([2], set())


def simple_paths(graph, x, y, trail=()):
    path = trail + (x,)
    if x == y:
        yield path
    else:
        for z in graph[x]:
            if z not in path:
                yield from simple_paths(graph, z, y, path)


def check_network(n, arcs):
    und, pred, children = (defaultdict(set) for _ in range(3))
    for x, y in arcs:
        children[x].add(y)
        pred[y].add(x)
        und[x].add(y)
        und[y].add(x)
    hybrids = [i for i in range(n) if len(pred[i]) == 2]
    below = {r: reachable(children, r) for r in hybrids}
    closed = all(y == r or ((x in below[r]) == (y in below[r]))
                 for r in hybrids for x, y in arcs)
    together = False
    for r, s in combinations(hybrids, 2):
        if s not in below[r]:
            continue
        paths = simple_paths(und, r, s)
        if any(set(a[1:-1]).isdisjoint(b[1:-1]) for a, b in combinations(paths, 2)):
            together = True
            break
    assert closed == (not together)
    forest = defaultdict(set)
    for x, y in arcs:
        if y not in hybrids:
            forest[x].add(y)
            forest[y].add(x)
    for r in hybrids:
        a, b = pred[r]
        if b not in reachable(forest, a, set(range(n))-{r}):
            break
    else:
        assert closed
    if not closed:
        return
    base = treewidth(range(n), arcs)
    if hybrids:
        assert base >= 2
    for k in range(1, len(hybrids)+1):
        for selected in combinations(hybrids, k):
            extra = {tuple(pred[v]) for v in selected}
            assert treewidth(range(n), arcs | extra) == base


def check_fan(d):
    root, hybrid = 0, 1
    arms = range(2, d+2)
    arcs = {(root, i) for i in arms} | {(i, hybrid) for i in arms}
    arcs |= {(i, d+1+i) for i in arms} | {(hybrid, d+2)}
    vertices = range(2*d+3)
    assert treewidth(vertices, arcs) == 2
    assert treewidth(vertices, arcs | set(combinations(arms, 2))) == d


if __name__ == '__main__':
    for d in range(2, 8):
        check_fan(d)
    for n in (3, 5, 7, 9):
        for arcs in binary_dags(n):
            check_network(n, arcs)
    vertices, arcs, _, _ = construct(1)
    assert treewidth(vertices, arcs) == 2
    print("Exact elimination, disjoint paths, closed cuts and partial moral graphs passed.")
