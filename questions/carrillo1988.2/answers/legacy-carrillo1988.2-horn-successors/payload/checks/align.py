"""Sum-of-pairs alignment on pair-certified cells, with output-sensitive successor search."""
from collections import deque
from dataclasses import dataclass
from itertools import combinations
from math import inf


def edit_table(a, b):
    rows = [list(range(len(b) + 1))]
    for x in a:
        prev = rows[-1]
        row = [prev[0] + 1]
        for j, y in enumerate(b, 1):
            row.append(min(row[-1] + 1, prev[j] + 1, prev[j-1] + (x != y)))
        rows.append(row)
    return rows


def certified_bands(strings, upper):
    data = {}
    baseline = 0
    for i, j in combinations(range(len(strings)), 2):
        a, b = strings[i], strings[j]
        prefix = edit_table(a, b)
        suffix = edit_table(a[::-1], b[::-1])
        lower = prefix[-1][-1]
        data[i, j] = (prefix, suffix, lower)
        baseline += lower
    slack = upper - baseline
    if slack < 0:
        raise ValueError('upper bound below the sum of pairwise optima')
    bands = {}
    for (i, j), (prefix, suffix, lower) in data.items():
        n, m = len(strings[i]), len(strings[j])
        bands[i, j] = {(a,b) for a in range(n+1) for b in range(m+1)
                       if prefix[a][b] + suffix[n-a][m-b] <= lower+slack}
    return bands


def successors(x, limits, bands):
    """Enumerate each nonzero legal move at an admissible current cell exactly once."""
    k = len(x)
    implied = [[] for _ in x]
    conflict = []
    banned = {i for i in range(k) if x[i] == limits[i]}
    for (i, j), region in bands.items():
        a, b = x[i], x[j]
        if (a,b) not in region:
            raise ValueError('current cell must be admissible')
        if (a+1,b) not in region:
            implied[i].append(j)
        if (a,b+1) not in region:
            implied[j].append(i)
        if (a+1,b+1) not in region:
            conflict.append((i,j))

    def viable(ones, zeros):
        closure = set(ones)
        queue = list(ones)
        while queue:
            i = queue.pop()
            if i in zeros or i in banned:
                return False
            for j in implied[i]:
                if j not in closure:
                    closure.add(j)
                    queue.append(j)
        return all(i not in closure or j not in closure for i,j in conflict)

    # Store only the chosen branch at each depth. Temporary closure is local to a test.
    def descend(i, ones, zeros):
        if not viable(ones, zeros):
            return
        if i == k:
            if ones:
                yield tuple(j in ones for j in range(k))
            return
        ones.add(i)
        yield from descend(i + 1, ones, zeros)
        ones.remove(i)
        zeros.add(i)
        yield from descend(i + 1, ones, zeros)
        zeros.remove(i)

    yield from descend(0, set(), set())


def column_cost(strings, x, mask):
    col = [strings[i][p] if mask[i] else None for i,p in enumerate(x)]
    return sum(a != b for i,a in enumerate(col) for b in col[i+1:])


@dataclass
class Result:
    value: int
    cells: list
    optimal_edges: list
    sink: int
    reachable_edges: int

    def paths(self, u=0):
        if u == self.sink:
            yield ()
        for v in self.optimal_edges[u]:
            mask = tuple(y > x for x,y in zip(self.cells[u], self.cells[v]))
            for suffix in self.paths(v):
                yield (mask,) + suffix


def align(strings, bands=None):
    """All minimum paths. Supplied pair bands must preserve the desired optima."""
    if not strings:
        raise ValueError('at least one string is required')
    k = len(strings)
    limits = tuple(map(len,strings))
    if bands is None:
        upper = sum(column_cost(strings, tuple(min(i,n) for n in limits),
                                tuple(i < n for n in limits)) for i in range(max(limits)))
        bands = certified_bands(strings, upper)
    start = (0,) * k
    cells = [start]
    ids = {start: 0}
    edges = [[]]
    indegree = [0]
    edge_count = 0
    # Growing-list traversal discovers the viable graph once per reachable cell.
    for u, x in enumerate(cells):
        for mask in successors(x, limits, bands):
            y = tuple(a + b for a,b in zip(x, mask))
            if y not in ids:
                ids[y] = len(cells)
                cells.append(y)
                edges.append([])
                indegree.append(0)
            v = ids[y]
            edges[u].append((v,column_cost(strings,x,mask)))
            indegree[v] += 1
            edge_count += 1
    if limits not in ids:
        raise ValueError('the supplied bands disconnect the endpoint')
    # Kahn ordering accounts for arcs whose targets were discovered earlier.
    queue = deque(u for u,d in enumerate(indegree) if d == 0)
    order = []
    while queue:
        u = queue.popleft()
        order.append(u)
        for v,_ in edges[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    sink = ids[limits]
    value = [inf] * len(cells)
    value[sink] = 0
    keep = [[] for _ in cells]
    for u in reversed(order):
        for v,w in edges[u]:
            value[u] = min(value[u], w + value[v])
        if value[u] != inf:
            keep[u] = [v for v,w in edges[u] if w+value[v] == value[u]]
    return Result(value[0], cells, keep, sink, edge_count)
