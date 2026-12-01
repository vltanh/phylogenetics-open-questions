"""Exact strict OPSM with separate row and column deletion budgets.

Input is a rectangular list of rows over an ordered domain. A witness is (rows,
ordered columns), using zero-based input indices. None denotes infeasibility.
"""
from collections import Counter
from itertools import combinations


def solve(matrix, a, b):
    n, m = len(matrix), len(matrix[0])
    if not (0 <= a < n and 0 <= b < m and all(len(row) == m for row in matrix)):
        raise ValueError("require rectangular nonempty input and positive requested dimensions")
    for anchor in range(a + 1):
        order = sorted(range(m), key=matrix[anchor].__getitem__)

        def search(rows, cols, ar, bc):
            for r in rows:
                for u, v in zip(cols, cols[1:]):
                    if matrix[r][u] >= matrix[r][v]:
                        if r != anchor and ar:
                            witness = search(tuple(i for i in rows if i != r), cols, ar - 1, bc)
                            if witness is not None:
                                return witness
                        if bc:
                            for c in (u, v):
                                witness = search(rows, tuple(i for i in cols if i != c), ar, bc - 1)
                                if witness is not None:
                                    return witness
                        return None
            return rows, cols

        found = search(tuple(range(n)), tuple(order), a, b)
        if found is not None:
            return found
    return None


def violations(matrix):
    """IDs 0..n-1 are rows, IDs n..n+m-1 are columns."""
    n, m = len(matrix), len(matrix[0])
    for u, v in combinations(range(m), 2):
        signs = [[], []]
        for r, row in enumerate(matrix):
            if row[u] == row[v]:
                yield (r, n+u, n+v)
            else:
                signs[int(row[u] < row[v])].append(r)
        for s in signs[0]:
            for t in signs[1]:
                yield (min(s,t), max(s,t), n+u, n+v)


def kernel(matrix, a, b):
    """Return retained original indices and the reduced budgets."""
    n, m = len(matrix), len(matrix[0])
    k = a + b
    counts = Counter()
    vertices = set()
    for edge in violations(matrix):
        subs = [s for w in range(len(edge)+1) for s in combinations(edge, w)]
        if any(counts[s] >= (k+1)**(4-len(s)) for s in subs):
            continue
        counts.update(subs)
        vertices.update(edge)
    # A single filler of each sort suffices when budgets are capped at its size.
    # For strictly positive residual quotas instead keep at least a+1 and b+1.
    rows = sorted(set(range(a+1)) | {i for i in vertices if i < n})
    cols = sorted(set(range(b+1)) | {i-n for i in vertices if i >= n})
    return rows, cols, a, b


def paired_row(blocks, reversed_blocks):
    """A permutation of 0,...,2*blocks-1 made of adjacent swaps."""
    return tuple(x for i in range(blocks)
                 for x in ((2*i+1,2*i) if i in reversed_blocks else (2*i,2*i+1)))


def row_budget_instance(vertices, edges, k):
    blocks = len(edges)
    matrix = [paired_row(blocks, ())] * (k+1)
    for v in range(vertices):
        matrix.append(paired_row(blocks, {i for i, e in enumerate(edges) if v in e}))
    return matrix, k, blocks - k*(k-1)//2


def column_budget_instance(vertices, edges, k):
    majority = len(edges) + 1
    matrix = [paired_row(vertices, ())] * majority
    matrix += [paired_row(vertices, set(e)) for e in edges]
    return matrix, len(edges) - k*(k-1)//2, k
