"""Exact separation of binary-child and deepest cherry cuts."""

from collections import deque
from fractions import Fraction


def quadratic(matrix, vector):
    return sum(vector[i] * value * vector[j]
               for i, row in enumerate(matrix) for j, value in enumerate(row))


def negative_direction(matrix):
    """Find a rational direction certifying non-PSD for a symmetric square matrix."""
    a = [[Fraction(value) for value in row] for row in matrix]
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("PSD separation requires a square matrix")
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(i)):
        raise ValueError("PSD separation requires a symmetric matrix")
    if not n:
        return None
    for i in range(n):
        if a[i][i] < 0:
            return tuple(Fraction(i == j) for j in range(n))
    for i in range(n):
        if a[i][i] == 0:
            for j in range(n):
                if a[i][j]:
                    direction = [Fraction()] * n
                    direction[i] = 1
                    direction[j] = -a[i][j] / (1 + a[j][j])
                    return tuple(direction)

    pivot = next((i for i in range(n) if a[i][i] > 0), None)
    if pivot is None:
        return None
    remain = [i for i in range(n) if i != pivot]
    schur = [[a[i][j] - a[i][pivot] * a[pivot][j] / a[pivot][pivot]
              for j in remain] for i in remain]
    reduced = negative_direction(schur)
    if reduced is None:
        return None
    direction = [Fraction()] * n
    for i, value in zip(remain, reduced):
        direction[i] = value
    direction[pivot] = -sum(a[pivot][i] * direction[i] for i in remain) / a[pivot][pivot]
    return tuple(direction)


def binary_child_matrix(coarse, fine):
    """Compute the cross-level matrix using the matrices' own diagonals."""
    return tuple(
        tuple(2*fine[i][j]-coarse[i][j] +
              (coarse[i][i]-fine[i][i] if i == j else 0)
              for j in range(len(coarse)))
        for i in range(len(coarse))
    )


def deepest_matching(penultimate, deepest, depth):
    scale = 4**depth
    return tuple(tuple(scale*(penultimate[i][j]-deepest[i][j]) if i != j else 0
                       for j in range(len(deepest))) for i in range(len(deepest)))


def _minimum_cut(capacity, source, sink):
    """Edmonds–Karp with exact rational capacities on an undirected graph."""
    residual = [list(row) for row in capacity]
    value = Fraction()
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, cap in enumerate(residual[u]):
                if cap > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return value, set(parent)

        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        flow = min(residual[u][v] for u, v in path)
        value += flow
        for u, v in path:
            residual[u][v] -= flow
            residual[v][u] += flow


def cut_tree(capacity):
    """Gusfield's parent-update form of the Gomory–Hu cut tree."""
    root = 0
    parents = {v: root for v in range(1,len(capacity))}
    values = {}
    for source in range(1,len(capacity)):
        target = parents[source]
        value, side = _minimum_cut(capacity, source, target)
        values[source] = value
        for other in side:
            if other != source and parents.get(other) == target:
                parents[other] = source
        if target != root and parents[target] in side:
            parents[source] = parents[target]
            parents[target] = source
            values[source] = values[target]
            values[target] = value
    return tuple((v, parent, values[v]) for v,parent in parents.items())


def deepest_odd_cut(matching):
    """Return a minimum odd cut as (capacity, taxon subset)."""
    n = len(matching)
    if n == 0:
        raise ValueError("at least one taxon is required")
    if any(len(row) != n for row in matching):
        raise ValueError("matching matrix must be square")
    m = [[Fraction(value) for value in row] for row in matching]
    if any(m[i][i] != 0 or any(m[i][j] != m[j][i] or m[i][j] < 0
                               for j in range(n)) for i in range(n)):
        raise ValueError("matching must be symmetric, nonnegative and zero diagonal")
    slacks = [1-sum(row) for row in m]
    if any(slack < 0 for slack in slacks):
        raise ValueError("matching degrees may not exceed one")
    capacity = tuple(tuple(row + [slack]) for row, slack in zip(m, slacks))
    capacity += (tuple(slacks + [0]),)
    tree = cut_tree(capacity)
    neighbors = [[] for _ in capacity]
    for u,v,_ in tree:
        neighbors[u].append(v)
        neighbors[v].append(u)

    # Root the cut tree at the auxiliary vertex. A subtree with an odd
    # number of original taxa is exactly an eligible odd terminal cut.
    parent = {n: None}
    order = [n]
    for u in order:
        for v in neighbors[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    descendants = [{v} for v in range(len(capacity))]
    candidates = []
    for v in reversed(order[1:]):
        subset = descendants[v]
        if len(subset) % 2:
            value = sum(capacity[i][j] for i in subset
                        for j in range(len(capacity)) if j not in subset)
            candidates.append((value, tuple(sorted(subset))))
        descendants[parent[v]].update(subset)
    return min(candidates)


def balanced_subset_rhs(n, level, subset_size):
    if n < 2 or n & (n-1) or not (0 <= level < n.bit_length()):
        raise ValueError("require a power-of-two leaf count and valid level")
    if not 0 <= subset_size <= n:
        raise ValueError("invalid subset size")
    block_size = n >> level
    remainder = subset_size % block_size
    return remainder * (block_size-remainder)
