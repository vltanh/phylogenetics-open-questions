"""Exact strict order-preserving submatrix search. Row and column IDs are zero-based."""
from itertools import pairwise


def solve(matrix, k, s):
    """Return exactly k rows and s ordered columns or None for infeasibility.

    Entries may be tied. Each row must have the same length and all entries
    must belong to a linearly ordered domain.
    """
    n = len(matrix)
    m = len(matrix[0]) if n else 0
    if k < 1 or s < 1:
        raise ValueError("row and column thresholds must be positive")
    if any(len(row) != m for row in matrix):
        raise ValueError("matrix must be rectangular")
    if k > n or s > m:
        return None

    for anchor in range(n - k + 1):
        order = tuple(sorted(range(m), key=lambda j: (matrix[anchor][j], j)))
        # Store only the next branch at each depth; no Python recursion limit.
        stack = [(tuple(range(n)), order)]
        while stack:
            rows, columns = stack.pop()
            conflict = None
            for i in rows:
                for x, y in pairwise(columns):
                    if not matrix[i][x] < matrix[i][y]:
                        conflict = i, x, y
                        break
                if conflict is not None:
                    break
            if conflict is None:
                return rows[:k], columns[:s]
            i, x, y = conflict
            if len(columns) > s:
                stack.append((rows, tuple(j for j in columns if j != x)))
                stack.append((rows, tuple(j for j in columns if j != y)))
            if i != anchor and len(rows) > k:
                stack.append((tuple(j for j in rows if j != i), columns))
    return None


def pair_row(size, swaps):
    """Permutation of ranks on size adjacent pairs; swap precisely the indexed pairs."""
    return tuple(2 * j + (t ^ (j in swaps)) for j in range(size) for t in (0, 1))


def row_instance(vertices, edges, target):
    """Clique instance to OPSM with row-deletion budget target."""
    e = len(edges)
    matrix = [pair_row(e, ())] * (target + 1)
    matrix += [pair_row(e, {i for i, edge in enumerate(edges) if v in edge})
               for v in range(vertices)]
    return matrix, len(matrix) - target, e + target * (target - 1) // 2


def column_instance(vertices, edges, target):
    """Clique instance to OPSM with column-deletion budget target."""
    e = len(edges)
    matrix = [pair_row(vertices, ())] * (e + 1)
    matrix += [pair_row(vertices, edge) for edge in edges]
    return matrix, e + 1 + target * (target - 1) // 2, 2 * vertices - target


def matching_solve(matrix, k, s):
    """Use the row/pair conflict graph when disputed column pairs form a matching.

    Returns (supported, witness). The supported flag is false on unrestricted
    inputs outside this subclass, true even on infeasible inputs in the class.
    """
    n, m = len(matrix), len(matrix[0])
    disputed = []
    occupied = set()
    for x in range(m):
        for y in range(x + 1, m):
            if (all(row[x] < row[y] for row in matrix) or
                    all(row[x] > row[y] for row in matrix)):
                continue
            if x in occupied or y in occupied:
                return False, None
            occupied.update((x, y))
            disputed.append((x, y))
    if k > n or s > m:
        return True, None
    if min(k, s) < 1:
        raise ValueError("positive thresholds required")
    vertices = set(range(n + len(disputed)))
    for anchor in range(n-k+1):
        order = sorted(range(m), key=lambda x: (matrix[anchor][x], x))
        position = {x: j for j, x in enumerate(order)}
        edges = []
        cover = set()
        for j, (x, y) in enumerate(disputed):
            if position[x] > position[y]:
                x, y = y, x
            q = n + j
            for i, row in enumerate(matrix):
                if not row[x] < row[y]:
                    edges.append((i, q))
                    if i not in cover and q not in cover:
                        cover.update((i, q))
        ordered = sorted(cover)
        for mask in range(1 << len(ordered)):
            keep = {x for j, x in enumerate(ordered) if mask & (1 << j)}
            if any(i in keep and q in keep for i, q in edges):
                continue
            blocked = {q for i, q in edges if i in keep} | {i for i, q in edges if q in keep}
            keep |= vertices - cover - blocked
            rows = tuple(i for i in range(n) if i in keep)
            if anchor not in keep or len(rows) < k:
                continue
            remove = {y for j, (x, y) in enumerate(disputed) if n+j not in keep}
            columns = tuple(x for x in order if x not in remove)
            if len(columns) >= s:
                return True, (rows[:k], columns[:s])
    return True, None
