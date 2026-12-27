"""Maximum-weight trace by global ordered labels and derandomized row shifts.

The inputs are row lengths and matches (row, position, row, position, weight), with
zero-based indices and rational weights. Edges of nonpositive weight may be omitted. The return value includes
a feasible alignment and upper and lower certificates. Integer labels on each
row, together with their ordering across rows, describe all alignment columns.
"""

from collections import deque
from fractions import Fraction as F
from forest import forest_labels


def minimum_cut(graph, source, sink):
    """Return the source side using Edmonds and Karp’s method with exact capacities."""
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, capacity in graph[u].items():
                if capacity > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return set(parent)
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        flow = min(graph[u][v] for u, v in path)
        for u, v in path:
            graph[u][v] -= flow
            graph[v][u] += flow


def optimal_labels(lengths, edges):
    total = sum(lengths)
    if total <= 1:
        return [list(range(n)) for n in lengths]
    width = total - 1
    starts = []
    pos = 0
    for n in lengths:
        starts.append(pos)
        pos += n
    source, sink = total * width, total * width + 1
    graph = [{} for _ in range(sink + 1)]

    def node(v, k):
        if k == 0:
            return source
        if k == total:
            return sink
        return v * width + k - 1

    def arc(u, v, w):
        graph[u][v] = graph[u].get(v, 0) + w
        graph[v].setdefault(u, 0)

    inf = width * sum(e[-1] for e in edges) + 1
    for v in range(total):
        for k in range(2, total):
            arc(node(v, k), node(v, k - 1), inf)
    for i, n in enumerate(lengths):
        for j in range(n - 1):
            v = starts[i] + j
            for k in range(total):
                arc(node(v, k), node(v + 1, k + 1), inf)
    for i, a, j, b, w in edges:
        u = starts[i] + a
        v = starts[j] + b
        for k in range(1, total):
            arc(node(u, k), node(v, k), w)
            arc(node(v, k), node(u, k), w)
    side = minimum_cut(graph, source, sink)
    return [
        [sum(node(starts[i] + j, k) in side for k in range(1, total)) for j in range(n)]
        for i, n in enumerate(lengths)
    ]


def round_labels(labels, edges):
    """Choose the best expected shift width, then set offsets by conditional means."""
    if not edges:
        return labels, F(0), 1
    incident = [[] for _ in labels]
    for i, a, j, b, w in edges:
        d = labels[i][a] - labels[j][b]
        incident[i].append((j, d, w))
        incident[j].append((i, -d, w))
    gaps = [(abs(labels[i][a] - labels[j][b]), w) for i, a, j, b, w in edges]
    maxwidth = max(1, 2 * max(d for d, w in gaps))

    def expectation(k):
        return sum(w * max(0, k - d) for d, w in gaps) / F(k * k)

    best = max(range(1, maxwidth + 1), key=expectation)
    offsets = []
    for i, row in enumerate(incident):

        def reward(u):
            # Multiply the still-random expectation by best, a common factor.
            return sum(
                w
                * (best * int(u + d == offsets[j]) if j < i else int(0 <= u + d < best))
                for j, d, w in row
            )

        offsets.append(max(range(best), key=reward))
    out = [[t + offsets[i] for t in row] for i, row in enumerate(labels)]
    return out, expectation(best), best


def score(labels, edges):
    return sum(w for i, a, j, b, w in edges if labels[i][a] == labels[j][b])


def trace(lengths, edges):
    lengths = list(lengths)
    if any(type(n) is not int or n < 0 for n in lengths):
        raise ValueError("Invalid row length.")
    original_edges = list(edges)
    matches = []
    active = [set() for _ in lengths]
    for i, a, j, b, w in original_edges:
        if not (
            all(type(x) is int for x in (i, a, j, b))
            and 0 <= i < len(lengths)
            and 0 <= j < len(lengths)
            and i != j
            and 0 <= a < lengths[i]
            and 0 <= b < lengths[j]
        ):
            raise ValueError("Invalid match.")
        if w > 0:
            matches.append((i, a, j, b, F(w)))
            active[i].add(a)
            active[j].add(b)
    weighted = sum((e[-1] for e in matches), F(0))
    if not matches:
        return {
            "columns": [list(range(n)) for n in lengths],
            "score": 0,
            "upper": 0,
            "expectation": 0,
            "distortion": 0,
            "width": None,
            "method": "empty",
            "pair_upper": 0,
            "selected": [],
        }
    indices = [{j: k for k, j in enumerate(sorted(row))} for row in active]
    core = [len(row) for row in active]
    matches = [(i, indices[i][a], j, indices[j][b], w) for i, a, j, b, w in matches]
    labels = optimal_labels(core, matches)
    absolute = sum(w * abs(labels[i][a] - labels[j][b]) for i, a, j, b, w in matches)
    alternatives = [
        round_labels(candidate, matches)
        for candidate in (labels, [list(range(n)) for n in core])
    ]
    out, _, width = max(alternatives, key=lambda a: score(a[0], matches))
    method = "shifts"
    forest, pair_upper = forest_labels(core, matches)
    if score(forest, matches) > score(out, matches):
        out, width, method = forest, None, "forest"
    # Spread occupied core columns far enough to insert all intervening omitted characters.
    expanded = []
    stride = 1 + max(lengths)
    for i, n in enumerate(lengths):
        row = []
        for j in range(n):
            col = (
                (1 + out[i][indices[i][j]]) * stride
                if j in indices[i]
                else (row[-1] + 1 if row else 0)
            )
            row.append(col)
        expanded.append(row)
    selected = [
        index
        for index, (i, a, j, b, w) in enumerate(original_edges)
        if w > 0 and expanded[i][a] == expanded[j][b]
    ]
    return {
        "selected": selected,
        "columns": expanded,
        "score": score(out, matches),
        "upper": min(pair_upper, weighted - absolute / (sum(core) - 1)),
        "expectation": max(a[1] for a in alternatives),
        "distortion": absolute,
        "width": width,
        "pair_upper": pair_upper,
        "method": method,
    }
