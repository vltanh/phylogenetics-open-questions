"""Check endpoint decisions by independent permutations and cover certificates."""
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
import json
import sys

from verify import min_cover, one_side_consecutive

CODE = Path(__file__).resolve().parents[1] / "code"
sys.path.insert(0, str(CODE))
from intervals import FreeColumns, solve


def check(n, rows, exhaustive=False):
    out = solve({"columns": n, "rows": rows})
    m = len(rows)
    edges = {(i, j) for i, row in enumerate(rows) if row is not None
             for j in range(row[0], row[1]+1)}
    answer = out["biconvex"]
    if exhaustive:
        assert answer == one_side_consecutive(n, m, {(j, i) for i, j in edges})
        assert out["cover"]["size"] == min_cover(m, n, edges)
    if answer:
        order = out["row_order"]
        assert sorted(order) == list(range(m))
        for j in range(n):
            indices = [k for k, i in enumerate(order) if (i, j) in edges]
            assert not indices or indices[-1]-indices[0]+1 == len(indices)
    else:
        x, y, z = out["obstruction"]
        assert all(rows[x][j] < rows[y][j] < rows[z][j] for j in (0, 1))
    cover = out["cover"]
    left, right = set(cover["rows"]), set(cover["columns"])
    assert all(i in left or j in right for i, j in edges)
    matches = out["matching"]
    assert len(left)+len(right) == len(matches) == cover["size"]
    assert len(matches) == len({i for i, j in matches}) == len({j for i, j in matches})
    assert all(tuple(e) in edges for e in matches)
    return out


def main():
    rng = Random(318)
    for n in range(5):
        choices = [None] + [[i, j] for i in range(n) for j in range(i, n)]
        for m in range(6):
            for multiset in combinations_with_replacement(choices, m):
                rows = list(multiset)
                rng.shuffle(rows)
                check(n, rows, True)
    for n in (8, 65, 127, 256):
        for _ in range(5):
            rows = [sorted([rng.randrange(n), rng.randrange(n)]) for _ in range(n*2)]
            check(n, rows)
    for n in (1, 8, 32, 257, 2049, 10000):
        free = FreeColumns(n)
        live = [True]*n
        for _ in range(2*n):
            left = rng.randrange(n)
            right = rng.randrange(left, n)
            want = next((j for j in range(left, right+1) if live[j]), None)
            assert free.take(left, right) == want
            if want is not None:
                live[want] = False
        for j, available in enumerate(live):
            if available:
                assert free.take(0, n-1) == j
        assert free.take(0, n-1) is None
    for path, yes in (("example", False), ("biconvex", True)):
        data = json.loads((CODE / (path+".json")).read_text())
        assert check(data["columns"], data["rows"])["biconvex"] == yes
    print("Endpoint recognition, minimum cover and successor tests passed.")


if __name__ == "__main__":
    main()
