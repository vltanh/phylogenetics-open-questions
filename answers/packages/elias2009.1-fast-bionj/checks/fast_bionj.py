"""BioNJ with either all-pairs or Fast Neighbor Joining candidate selection."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys


def bionj(matrix, visible_only=True):
    """Return edge triples, the merge trace, and the number of Q evaluations."""
    n = len(matrix)
    if n < 3 or any(len(row) != n for row in matrix):
        raise ValueError("Require a square matrix on at least three taxa")
    if any(matrix[i][i] != 0 for i in range(n)):
        raise ValueError("Require zero diagonal")
    if any(matrix[i][j] != matrix[j][i] for i, j in combinations(range(n), 2)):
        raise ValueError("Require a symmetric matrix")

    # Matrices keep original and newly formed cluster IDs in stable positions.
    cap = 2 * n - 2
    d = [[0] * cap for _ in range(cap)]
    variance = [[0] * cap for _ in range(cap)]
    dsum = [0] * cap
    vsum = [0] * cap
    active = list(range(n))
    for i in active:
        d[i][:n] = matrix[i]
        variance[i][:n] = matrix[i]
        dsum[i] = sum(matrix[i])
        vsum[i] = dsum[i]

    evaluations = 0

    def q(i, j):
        nonlocal evaluations
        evaluations += 1
        return (len(active) - 2) * d[i][j] - dsum[i] - dsum[j]

    def nearest(i):
        return min((q(i, j), j) for j in active if j != i)[1]

    def pair(i, j):
        return (i, j) if i < j else (j, i)

    candidates = {pair(i, nearest(i)) for i in active} if visible_only and n > 3 else set()
    edges = []
    trace = []
    while len(active) > 3:
        m = len(active)
        pairs = candidates if visible_only else combinations(active, 2)
        score, a, b = min((q(i, j), i, j) for i, j in pairs)
        v_ab = variance[a][b]
        lam = Fraction(1, 2)
        if v_ab:
            lam += (vsum[b] - vsum[a]) / (2 * (m - 2) * v_ab)
        lam = min(1, max(0, lam))
        branch_a = (d[a][b] + (dsum[a] - dsum[b]) / (m - 2)) / 2
        branch_b = d[a][b] - branch_a
        new = n + len(trace)
        edges.extend([(new, a, branch_a), (new, b, branch_b)])
        trace.append((a, b, lam, score))

        retained = [k for k in active if k != a and k != b]
        correction = lam * (1 - lam) * v_ab
        for k in retained:
            d_new = lam * (d[a][k] - branch_a) + (1 - lam) * (d[b][k] - branch_b)
            v_new = lam * variance[a][k] + (1 - lam) * variance[b][k] - correction
            d[k][new] = d[new][k] = d_new
            variance[k][new] = variance[new][k] = v_new
            dsum[k] += d_new - d[a][k] - d[b][k]
            vsum[k] += v_new - variance[a][k] - variance[b][k]
            dsum[new] += d_new
            vsum[new] += v_new
        active = retained + [new]
        if visible_only and len(active) > 3:
            candidates = {e for e in candidates if a not in e and b not in e}
            candidates.add(pair(new, nearest(new)))

    a, b, c = active
    root = n + len(trace)
    for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
        edges.append((root, i, (d[i][j] + d[i][k] - d[j][k]) / 2))
    return edges, trace, evaluations


def splits(edges, leaves):
    graph = {}
    for u, v, _ in edges:
        graph.setdefault(u, []).append(v)
        graph.setdefault(v, []).append(u)
    leaf_set = frozenset(range(leaves))
    result = set()
    for a, b, _ in edges:
        stack = [(a, b)]
        part = set()
        while stack:
            x, previous = stack.pop()
            if x in leaf_set:
                part.add(x)
            stack.extend((y, x) for y in graph[x] if y != previous)
        if 1 < len(part) < leaves - 1:
            # The side containing label zero canonically represents the split.
            result.add(frozenset(part) if 0 in part else leaf_set - part)
    return result


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    matrix = [[Fraction(entry) for entry in row] for row in data]
    edges, _, visits = bionj(matrix, "--all-pairs" not in sys.argv[2:])
    print(json.dumps({"edges": [[u, v, str(length)] for u, v, length in edges],
                      "score_evaluations": visits}))
