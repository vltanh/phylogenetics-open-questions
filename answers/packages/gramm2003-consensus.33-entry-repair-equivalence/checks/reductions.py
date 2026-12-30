"""Reduction graphs and the single internal gap construction on binary matrices."""

from itertools import combinations

from repair import fragment_graph


def row_graph(matrix):
    graph = {r: set() for r in range(len(matrix))}
    for r, s in combinations(graph, 2):
        if any(
            a is not None and b is not None and a != b
            for a, b in zip(matrix[r], matrix[s])
        ):
            graph[r].add(s)
            graph[s].add(r)
    return graph


def column_graph(matrix):
    width = len(matrix[0]) if matrix else 0
    graph = {c: set() for c in range(width)}
    for r in range(len(matrix)):
        graph[(r, 0)] = {(r, 1)}
        graph[(r, 1)] = {(r, 0)}
    for c in range(width):
        if {row[c] for row in matrix if row[c] is not None} != {0, 1}:
            continue
        for r, row in enumerate(matrix):
            if row[c] is not None:
                graph[(r, row[c])].add(c)
                graph[c].add((r, row[c]))
    return graph


def expand(graph, protected, k):
    """Form independent copies of protected vertices and expand incident edges."""
    if type(k) is not int or k < 0:
        raise ValueError("Expected a nonnegative budget")
    copies = {v: [(v, i) for i in range(k + 1 if v in protected else 1)] for v in graph}
    return {
        x: {y for u in graph[v] for y in copies[u]} for v in graph for x in copies[v]
    }


def reduction(matrix, mode, k):
    if mode == "row":
        return expand(row_graph(matrix), set(), k)
    if mode == "column":
        graph = column_graph(matrix)
        return expand(graph, {x for x in graph if isinstance(x, tuple)}, k)
    if mode == "entry":
        graph = fragment_graph(matrix)
        return expand(graph, {v for v in graph if v[0] == "row"}, k)
    raise ValueError("Unknown deletion model")


def single_gap(matrix):
    """Discard empty rows. Expand nonempty gapless rows into blocks of width three."""
    result = []
    for row in matrix:
        positions = [c for c, x in enumerate(row) if x is not None]
        if not positions:
            continue
        start, end = positions[0], positions[-1] + 1
        if end - start != len(positions):
            raise ValueError("Expected gapless rows")
        padded = [None] * (3 * len(row))
        for c in positions:
            padded[3 * c : 3 * c + 3] = [0, None if c == start else 0, row[c]]
        result.append(padded)
    return result
