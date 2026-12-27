"""Recover the count of two-attachment level-two blobs on every core bridge."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "huber2022.1-level-two-distance-reconstruction"))
from reconstruct import rooted_splits


def normalize(distances):
    """On a valid shortest-distance matrix, return the suppressed matrix and counts.

    Splits are keyed by their shore away from leaf zero, including pendant splits.
    Integers index the leaves in the input matrix. The input is left untouched.
    """
    n = len(distances)
    if n < 2 or any(len(row) != n for row in distances):
        raise ValueError("expected a square matrix on at least two taxa")
    if any(type(x) is not int for row in distances for x in row):
        raise ValueError("expected integer distances")
    if any(distances[i][i] != 0 for i in range(n)) or any(
            distances[i][j] < 1 or
            distances[i][j] != distances[j][i] for i, j in combinations(range(n), 2)):
        raise ValueError("expected positive symmetric integer distances off the diagonal")
    if n == 2:
        t, residue = divmod(distances[0][1] - 1, 3)
        if residue:
            raise ValueError("two-taxon distance must equal 1 modulo 3")
        return [[0, 1], [1, 0]], {frozenset({1}): t}

    taxa = frozenset(range(n))
    shore = {i: frozenset({i}) for i in taxa}
    owner = list(range(n))
    neighbors = {i: [] for i in taxa}
    for v, cluster in enumerate(rooted_splits(distances), n):
        children = {owner[i] for i in cluster}
        if len(children) < 2:
            raise ValueError("a proper skeleton node requires two children")
        shore[v] = cluster
        neighbors[v] = list(children)
        for u in children:
            neighbors[u].append(v)
        for i in cluster:
            owner[i] = v
    top = owner[1]
    if shore[top] != taxa - {0}:
        raise ValueError("missing bridge at the root taxon")
    neighbors[top].append(0)
    neighbors[0].append(top)

    # For each oriented edge, store any taxon reached through that edge.
    representative = {}
    split = {}
    for v, adj in neighbors.items():
        for u in adj:
            if v == 0 or (u != 0 and shore[u] < shore[v]):
                near = shore[u]
            else:
                near = taxa - shore[v]
            representative[v, u] = min(near)
            split[v, u] = near if 0 not in near else taxa - near

    def floor_limb(v, u):
        x = representative[v, u]
        others = [representative[v, w] for w in neighbors[v] if w != u]
        return min(distances[x][y] + distances[x][z] - distances[y][z]
                   for y, z in combinations(others, 2)) // 2

    counts = {}
    for v, adj in neighbors.items():
        for u in adj:
            if v >= u:
                continue
            if v < n:
                recovered = (floor_limb(u, v) - 1) // 3
            else:
                x, y = representative[v, u], representative[u, v]
                recovered = (floor_limb(v, u) + floor_limb(u, v) - distances[x][y] - 1) // 3
            if recovered < 0:
                raise ValueError("negative serial-blob count")
            counts[split[v, u]] = recovered

    core = [list(row) for row in distances]
    for x in taxa:
        stack = [(x, None, 0)]
        while stack:
            v, parent, count = stack.pop()
            if v < n:
                core[x][v] -= 3 * count
            for u in neighbors[v]:
                if u != parent:
                    stack.append((u, v, count + counts[split[v, u]]))
    return core, counts


def reconstruct_compressed(shortest, longest):
    """Reconstruct from a valid pair of extremal matrices with binary run counts."""
    from reconstruct import reconstruct

    core_low, counts = normalize(shortest)
    n = len(shortest)
    if len(longest) != n or any(len(row) != n for row in longest):
        raise ValueError("the two distance matrices must use the same taxa")
    high = [list(row) for row in longest]
    taxa = frozenset(range(n))
    for inside, t in counts.items():
        if t:
            for x in inside:
                for y in taxa - inside:
                    high[x][y] -= 4*t
                    high[y][x] -= 4*t
    return reconstruct(core_low, high), counts
