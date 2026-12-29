"""Sound necessary tests; not sufficient for exact network realizability."""
from itertools import combinations


def strict_choice(ab, ac, bc):
    if not ab or not ac or not bc:
        return None
    for small, first, second, pos in (
        (ab, ac, bc, (0, 1, 2)),
        (ac, ab, bc, (1, 0, 2)),
        (bc, ab, ac, (2, 0, 1)),
    ):
        common = first & second
        if common and min(small) < max(common):
            lo, hi = min(small), max(common)
            out = [None, None, None]
            out[pos[0]], out[pos[1]], out[pos[2]] = lo, hi, hi
            return tuple(out)
    return None


def local_obstructions(data):
    n = len(data)
    assert all(len(row) == n for row in data)
    assert all(not data[i][i] for i in range(n))
    assert all(data[i][j] == data[j][i]
               and bool(data[i][j])
               and all(v > 0 for v in data[i][j])
               for i in range(n) for j in range(i + 1, n))
    return frozenset(t for t in combinations(range(n), 3)
        if strict_choice(data[t[0]][t[1]],
                         data[t[0]][t[2]],
                         data[t[1]][t[2]]) is None)


def disjoint_packing(H):
    used, packing = set(), []
    for triple in sorted(H):
        if used.isdisjoint(triple):
            packing.append(triple)
            used.update(triple)
    return tuple(packing)
