#!/usr/bin/env python3
"""Independent finite checks of the general Lean construction; not the proof."""
from itertools import combinations


def compatible(columns):
    supports = [{i for i, bit in enumerate(col) if bit} for col in columns]
    return all(a <= b or b <= a or not a & b for a, b in combinations(supports, 2))


def distinct_rows(columns, n):
    return len({tuple(col[i] for col in columns) for i in range(n)}) == n


def verify(n, m):
    cuts = list(range(n - 1)) + [0] * (m - n + 1)
    columns = [[int(i <= cut) for i in range(n)] for cut in cuts]
    assert compatible(columns)
    assert distinct_rows(columns, n)
    critical = {
        (j, i) for j, cut in enumerate(cuts) for i in range(n)
        if (cut >= 2 and i < cut) or i > cut + 1
    }
    assert len(critical) == m * (n - 2) - 1
    for j, i in critical:
        columns[j][i] ^= 1
        assert distinct_rows(columns, n), (n, m, j, i, "row collision")
        assert not compatible(columns), (n, m, j, i, "no conflict")
        columns[j][i] ^= 1
    assert n * m <= 6 * len(critical)
    return len(critical)


if __name__ == "__main__":
    instances = flips = 0
    for n in range(3, 15):
        for m in range(n - 1, n + 7):
            flips += verify(n, m)
            instances += 1
    print(f"Verified {instances} staircase instances and {flips} distinct-row bad flips.")
