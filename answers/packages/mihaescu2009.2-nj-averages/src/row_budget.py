"""An exact NJ reference and row-budget certificates for weighted trees."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

Number = int | Fraction
Matrix = Sequence[Sequence[Number]]
Edge = tuple[int, int, Number]


@dataclass(frozen=True)
class Result:
    splits: frozenset[int]
    joins: tuple[tuple[int, int], ...]


def canonical_split(mask: int, n: int) -> int:
    return min(mask, ((1 << n) - 1) ^ mask)


def tree_data(edges: Iterable[Edge]):
    neighbors = {}
    for a, b, length in edges:
        neighbors.setdefault(a, []).append((b, length))
        neighbors.setdefault(b, []).append((a, length))
    return neighbors


def tree_distances(edges: Sequence[Edge], n: int) -> list[list[Number]]:
    neighbors = tree_data(edges)
    matrix = [[0] * n for _ in range(n)]
    for start in range(n):
        todo = [(start, -1, 0)]
        while todo:
            vertex, last, distance = todo.pop()
            if vertex < n:
                matrix[start][vertex] = distance
            for neighbor, length in neighbors[vertex]:
                if neighbor != last:
                    todo.append((neighbor, vertex, distance + length))
    return matrix


def tree_splits(edges: Sequence[Edge], n: int) -> frozenset[int]:
    neighbors = tree_data(edges)
    found = set()
    for a, b, _ in edges:
        if min(a, b) < n:
            continue
        todo = [(a, b)]
        side = 0
        while todo:
            u, parent = todo.pop()
            if u < n:
                side |= 1 << u
            for v, _ in neighbors[u]:
                if v != parent:
                    todo.append((v, u))
        found.add(canonical_split(side, n))
    return frozenset(found)


def perturb(matrix: Matrix, entries: Iterable[tuple[int, int, Number]]) -> list[list[Number]]:
    out = [list(row) for row in matrix]
    for i, j, error in entries:
        out[i][j] += error
        out[j][i] += error
    return out


def positive_certificate(observed: Matrix, edges: Sequence[Edge]) -> tuple[Number, Number] | None:
    """Verify a proposed tree and length witness for the positive row theorem."""
    n = len(observed)
    if n < 4 or any(len(row) != n for row in observed):
        return None
    if any(observed[i][i] != 0 for i in range(n)):
        return None
    if any(observed[i][j] != observed[j][i] for i, j in combinations(range(n), 2)):
        return None

    neighbors = tree_data(edges)
    if len(edges) != 2*n-3 or len(neighbors) != 2*n-2:
        return None
    if any(leaf not in neighbors or len(neighbors[leaf]) != 1 for leaf in range(n)):
        return None
    if any(u < 0 or (u >= n and len(row) != 3) for u, row in neighbors.items()):
        return None
    if any(length <= 0 for _, _, length in edges):
        return None
    seen, todo = {0}, [0]
    while todo:
        u = todo.pop()
        for v, _ in neighbors[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    if seen != neighbors.keys():
        return None

    distances = tree_distances(edges, n)
    mu = min(length for i, j, length in edges if min(i, j) >= n)
    error = [[observed[i][j] - distances[i][j] for j in range(n)] for i in range(n)]
    for i, j in combinations(range(n), 2):
        if error[i][j] < 0 or (neighbors[i][0][0] == neighbors[j][0][0] and error[i][j]):
            return None
    budget = max(map(sum, error))
    return (mu, budget) if budget < 2 * mu else None


def nj_results(initial: Matrix, *, all_ties=False, recenter=False) -> Iterable[Result]:
    """Exact rational NJ; optionally enumerate all tie choices on small examples."""
    n = len(initial)
    current = tuple(1 << i for i in range(n))
    data = [list(map(Fraction, row)) for row in initial]

    def visit(partition, distances, splits, joins):
        size = len(partition)
        if size == 3:
            yield Result(splits, joins)
            return
        rows = [sum(row) for row in distances]
        q_values = [(distances[i][j] * (size-2) - rows[i] - rows[j], i, j)
                    for i, j in combinations(range(size), 2)]
        best = min(q_values)[0]
        for value, i, j in q_values:
            if value != best:
                continue
            a, b = partition[i], partition[j]
            kept = [k for k in range(size) if k not in (i, j)]
            survivors = [[distances[k][l] for l in kept] for k in kept]
            delta = distances[i][j] if recenter else 0
            newrow = [(distances[i][k] + distances[j][k] - delta) / 2 for k in kept]
            for row, d in zip(survivors, newrow):
                row.append(d)
            survivors.append(newrow + [Fraction()])
            merged = a | b
            yield from visit(tuple(partition[k] for k in kept)+(merged,), survivors,
                             splits | {canonical_split(merged,n)}, joins+((a,b),))
            if not all_ties:
                return

    yield from visit(current, data, frozenset(), ())


def quartet_costs(matrix: Matrix, a: int, b: int, c: int, d: int):
    return (
        matrix[a][b]+matrix[c][d],
        matrix[a][c]+matrix[b][d],
        matrix[a][d]+matrix[b][c],
    )


def caterpillar(groups: Sequence[Sequence[int]], pendant: Number, path: Sequence[Number]):
    n = sum(map(len, groups))
    return (
        [(n+i, leaf, pendant) for i, group in enumerate(groups) for leaf in group]
        + [(n+i,n+i+1,weight) for i,weight in enumerate(path)]
    )


def four_clades(size: int):
    """Four equal rooted clades around one unit-length central edge."""
    n = 4 * size
    edges = [(n,n+1,1)]
    internal = n+2

    def attach(parent: int, leaves: range) -> None:
        nonlocal internal
        if len(leaves) == 1:
            edges.append((parent,leaves.start,5))
            return
        here = internal
        internal += 1
        edges.append((parent,here,1))
        split = (leaves.start+leaves.stop)//2
        attach(here,range(leaves.start,split))
        attach(here,range(split,leaves.stop))

    for group in range(4):
        attach(n+group//2,range(group*size,(group+1)*size))
    return edges
