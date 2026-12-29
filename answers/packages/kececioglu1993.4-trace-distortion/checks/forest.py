"""Pairwise dynamic programming and the classical maximum spanning forest trace."""

from collections import defaultdict, deque


class Components:
    def __init__(self, items):
        self.parent = {v: v for v in items}

    def find(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, u, v):
        u, v = self.find(u), self.find(v)
        if u == v:
            return False
        self.parent[v] = u
        return True


def pair_trace(n, m, weights):
    table = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, m + 1):
            table[i][j] = max(
                table[i - 1][j],
                table[i][j - 1],
                table[i - 1][j - 1] + weights.get((i - 1, j - 1), 0),
            )
    i, j = n, m
    chosen = []
    while i and j:
        if table[i][j] == table[i - 1][j]:
            i -= 1
        elif table[i][j] == table[i][j - 1]:
            j -= 1
        else:
            i -= 1
            j -= 1
            chosen.append((i, j))
    return table[n][m], chosen


def forest_labels(lengths, matches):
    """Return a common alignment extending the forest and the sum of pair optima."""
    pair_weights = defaultdict(lambda: defaultdict(int))
    for i, a, j, b, w in matches:
        if i > j:
            i, a, j, b = j, b, i, a
        pair_weights[i, j][a, b] += w
    pairs = []
    for (i, j), weights in pair_weights.items():
        score, chosen = pair_trace(lengths[i], lengths[j], weights)
        pairs.append((score, i, j, chosen))
    rows = Components(range(len(lengths)))
    sites = Components((i, a) for i, n in enumerate(lengths) for a in range(n))
    for _, i, j, chosen in sorted(pairs, reverse=True):
        if rows.join(i, j):
            for a, b in chosen:
                sites.join((i, a), (j, b))

    after = {sites.find(v): set() for v in sites.parent}
    for i, n in enumerate(lengths):
        for a in range(n - 1):
            after[sites.find((i, a))].add(sites.find((i, a + 1)))
    indegree = dict.fromkeys(after, 0)
    for successors in after.values():
        for v in successors:
            indegree[v] += 1
    ready = deque(v for v, degree in indegree.items() if degree == 0)
    columns = {}
    while ready:
        v = ready.popleft()
        columns[v] = len(columns)
        for successor in after[v]:
            indegree[successor] -= 1
            if indegree[successor] == 0:
                ready.append(successor)
    if len(columns) != len(after):
        raise AssertionError("Pairwise traces on a forest must admit a common order.")
    return (
        [
            [columns[sites.find((i, a))] for a in range(n)]
            for i, n in enumerate(lengths)
        ],
        sum(score for score, *_ in pairs),
    )
