#!/usr/bin/env python3
"""Independent exact checks, followed by a small certified global regression."""

from fractions import Fraction as Q
from itertools import permutations, product
import json
from pathlib import Path
from random import Random

from model import circuit_condition, distance, indicator_lp, loop_free, matchings, solve_small, weight


def switch(w, f, g, i0):
    """Reachable-row switching, independent of any optimization solver."""
    active = {i0}
    while True:
        expanded = active | {k for i in active for k in range(len(f)) if f[i] == g[k]}
        if expanded == active:
            break
        active = expanded
    f1 = tuple(g[i] if i in active else f[i] for i in range(len(f)))
    g1 = tuple(f[i] if i in active else g[i] for i in range(len(f)))
    return f1, g1


def main():
    results = {}
    count = 0
    # Original Plucker minors and loop-free assignment test have separate code paths.
    for r, e in [(1, 1), (1, 2), (1, 3), (2, 3), (2, 4)]:
        for flat in product((-1, 0, 1), repeat=r * e):
            A = [flat[i * e:(i + 1) * e] for i in range(r)]
            assert circuit_condition(A, [0] * e) == loop_free(A)
            count += 1
    results["exhaustive_circuit_assignment_comparisons"] = count
    rng = Random(20261129)
    for _ in range(300):
        r, e = rng.choice([(2, 5), (3, 5), (3, 6)])
        A = [[rng.randrange(-5, 6) for j in range(e)] for i in range(r)]
        y = [rng.randrange(-5, 6) for j in range(e)]
        w = [[A[i][j] - y[j] for j in range(e)] for i in range(r)]
        assert circuit_condition(A, y) == loop_free(w)
    results["shifted_higher_rank_comparisons"] = 300
    count = 0
    for r, e in [(1, 3), (2, 3), (2, 4), (3, 4)]:
        w = [[Q(rng.randrange(-9, 10), rng.randrange(1, 5)) for j in range(e)] for i in range(r)]
        fs = matchings(r, e)
        for f, g in product(fs, repeat=2):
            for i0 in range(r):
                j = g[i0]
                if j in f:
                    continue
                f1, g1 = switch(w, f, g, i0)
                assert len(set(f1)) == r and len(set(g1)) == r
                assert set(f1) <= set(f) | {j} and j in f1
                assert weight(w, f1) + weight(w, g1) == weight(w, f) + weight(w, g)
                count += 1
    results["exact_alternating_switches"] = count
    # A loop-free initial matroid with a coloop; zero column prices cannot
    # certify its optimum.  Correct rectangular prices do.
    w = [[10, 9, 0], [10, 0, 9]]
    assert loop_free(w)
    assert max(weight(w, f) for f in matchings(2, 3)) == 19
    a, b = [9, 9], [1, 0, 0]
    assert all(w[i][j] <= a[i] + b[j] for i in range(2) for j in range(3))
    assert sum(a) + sum(b) == 19
    results["mandatory_column_fixture"] = "optimum 19; row prices (9,9), column prices (1,0,0)"
    data = json.loads((Path(__file__).parent / "fixture.json").read_text())
    lp = indicator_lp(data, 2)
    assert lp.count(" -> ") == len(data) * 2 * 3 * 3
    assert "free" in lp and "BigM" not in lp
    (Path(__file__).parent / "fixture.lp").write_text(lp)
    results["indicator_variables"] = len(data) * 2 * 3 * 3
    results["global_regression"] = solve_small(data, 2)
    assert results["global_regression"]["optimum"] == "4"
    out = Path(__file__).parent / "results.json"
    out.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
