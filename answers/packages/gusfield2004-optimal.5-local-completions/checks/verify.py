"""Compare local completion with globally enumerated completions on toy binary inputs."""

from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from local_completion import (choices, complete_cost, normalize,
                              possible_conflicts, solve)


def global_check(rows, root):
    coded = normalize(rows, root)
    m = len(coded[0])
    union = set()
    best = None
    for candidate in choices(coded):
        union.update(
            (i, j)
            for i, j in combinations(range(m), 2)
            if {"01", "10", "11"} <= {r[i] + r[j] for r in candidate}
        )
        cost = complete_cost(candidate)
        if cost is not None and (best is None or cost < best):
            best = cost
    potential = possible_conflicts(coded)
    assert union == {(i, j) for i, row in enumerate(potential) for j in row if i < j}

    answer = solve(rows, root)
    if best is None:
        assert answer is None
    else:
        cost, filled = answer
        assert len(filled) == len(rows)
        assert all(len(filled[i]) == len(row) for i, row in enumerate(rows))
        assert all(bit == "?" or filled[i][j] == bit
                   for i, row in enumerate(rows) for j, bit in enumerate(row))
        assert cost == best == complete_cost(normalize(filled, root))


def main():
    rng = Random(211)
    graphs = 0
    # Full two-site partial matrices with unordered distinct row patterns.
    pair_rows = ["".join(r) for r in product("01?", repeat=2)]
    for n in range(1, 5):
        for rows in combinations(pair_rows, n):
            global_check(rows, "00")
            graphs += 1

    none_count = nonzero_count = 0
    for _ in range(350):
        n, m = rng.randint(2, 6), rng.randint(2, 6)
        rows = ["".join(rng.choices("01?", weights=[4, 4, 1], k=m)) for _ in range(n)]
        if rng.randrange(2) == 0:
            rows[-1] = rows[0]
        if rng.randrange(3) == 0:
            rows = [r[0] + r for r in rows]
            m += 1
        root = "".join(rng.choices("01", k=m))
        global_check(rows, root)
        result = solve(rows, root)
        none_count += result is None
        nonzero_count += result is not None and result[0] > 0
    assert none_count > 0 and nonzero_count > 0

    # Separated duplicate columns straddle the only possible crossover.
    assert solve(["000", "010", "101", "111"]) is None
    assert solve(["00", "01", "10", "11"])[0] == 1

    # Hall's distinction matters when only two rows could witness three patterns.
    assert possible_conflicts(["??", "??", "00"]) == [set(), set()]

    # Interleaved components can be reconstructed independently.
    q = 20
    examples = []
    for i in range(q):
        for first, second in ("01", "10", "11", "?1"):
            row = ["0"] * (2 * q)
            row[i] = first
            row[i + q] = second
            examples.append("".join(row))
    cost, selected = solve(examples)
    assert cost == q == complete_cost(selected)

    # Normalization precedes run compression for an arbitrary known root.
    assert solve(["0?", "10", "01"], "10")[0] == 0
    print(f"{graphs} exhaustive partial patterns and 350 random matrices passed")
    print(f"{nonzero_count} random positive-gall optima and {none_count} infeasible cases")


if __name__ == "__main__":
    main()
