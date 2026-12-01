#!/usr/bin/env python3
"""Independent finite checks; the uniform results are proved in Lean."""
from itertools import combinations, product
import json
from pathlib import Path


def staircase(n, m):
    return tuple(tuple(int(i <= min(j, n - 2)) for j in range(m)) for i in range(n))


def rooted(matrix):
    for j, k in combinations(range(len(matrix[0])), 2):
        patterns = {(row[j], row[k]) for row in matrix}
        if {(1, 1), (1, 0), (0, 1)} <= patterns:
            return False
    return True


def unrooted(matrix):
    for j, k in combinations(range(len(matrix[0])), 2):
        if len({(row[j], row[k]) for row in matrix}) == 4:
            return False
    return True


def changed(matrix, entry):
    i, j = entry
    result = [list(row) for row in matrix]
    result[i][j] ^= 1
    return tuple(tuple(row) for row in result)


def cells(n, m):
    result = {}
    for a, j in product(range(n - 2), range(m)):
        t = min(j, n - 2)
        result[a, j] = (a if a < t else a + 2, j)
    assert len(set(result.values())) == (n - 2) * m
    rooted_entries = set(result.values()) - {result[0, 1]}
    unrooted_entries = rooted_entries - {result[n - 3, n - 3]}
    return result, rooted_entries, unrooted_entries


def main():
    checked = []
    reversals = 0
    for n in range(4, 13):
        for m in sorted({n - 1, n, n + 3, 2 * n - 2}):
            matrix = staircase(n, m)
            assert len(set(matrix)) == n
            assert rooted(matrix) and unrooted(matrix)
            candidates, cr, cu = cells(n, m)
            assert len(cr) == (n - 2) * m - 1
            assert len(cu) == (n - 2) * m - 2
            for entry in candidates.values():
                revised = changed(matrix, entry)
                assert len(set(revised)) == n, (n, m, entry, "duplicate rows")
                if entry in cr:
                    assert not rooted(revised), (n, m, entry, "rooted")
                if entry in cu:
                    assert not unrooted(revised), (n, m, entry, "unrooted")
                reversals += 1
            assert n * m <= 3 * len(cu)
            checked.append({"rows": n, "columns": m, "rooted_sensitive": len(cr),
                            "unrooted_sensitive": len(cu)})
    report = {"dimension_pairs": len(checked), "single_bit_reversals": reversals,
              "results": checked, "role": "independent check, not a proof"}
    Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(checked)} dimension pairs; {reversals} promise-preserving reversals")


if __name__ == "__main__":
    main()
