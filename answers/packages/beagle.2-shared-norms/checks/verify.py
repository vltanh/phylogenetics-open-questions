"""Independent dense powers and exhaustive plan search on synthetic matrices."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from certified_taylor import Plan, PowerBounds, SparseMatrix


def dense_norms(matrix, max_power):
    n = len(matrix)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    norms = [1]
    for _ in range(max_power):
        power = [
            [sum(matrix[i][k] * power[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)
        ]
        norms.append(max(sum(abs(power[i][j]) for i in range(n)) for j in range(n)))
    return norms


def exhaustive(norms, time, thresholds, max_pass):
    if time == 0 or norms[1] == 0:
        return Plan(0, 0, 0, 1)
    plans = []
    for degree, theta in thresholds:
        base = time * norms[1] / theta
        upper_scaling = max(1, -(-base.numerator // base.denominator))
        for p in [0, *range(2, max_pass + 1)]:
            if p and degree < p * (p - 1) - 1:
                continue
            for scaling in range(1, upper_scaling + 1):
                limit = theta * scaling
                if p == 0:
                    feasible = time * norms[1] <= limit
                else:
                    feasible = all(time**q * norms[q] <= limit**q for q in (p, p + 1))
                if feasible:
                    plans.append(Plan(degree * scaling, p, degree, scaling))
                    break
    return min(plans)


def sparse(matrix):
    return SparseMatrix(
        len(matrix), ((i, j, entry) for i, row in enumerate(matrix) for j, entry in enumerate(row))
    )


def main():
    rng = random.Random(20261204)
    threshold_sets = [
        [(1, Fraction(1, 5)), (3, Fraction(1)), (5, Fraction(9, 5)), (11, Fraction(3))],
        [(2, Fraction(1, 4)), (5, Fraction(3, 2)), (13, Fraction(3)), (20, Fraction(4))],
        [(1, Fraction(1, 3)), (5, Fraction(1)), (11, Fraction(2)), (55, Fraction(8))],
    ]
    result = {
        "dense_plan_comparisons": 0,
        "budget_bracket_comparisons": 0,
        "witnesses_checked": 0,
        "certified_without_all_columns": 0,
        "certified_signed_with_unresolved_norms": 0,
        "nonnegative_or_nonpositive_columns_probed": 0,
        "sign_majorant_component_comparisons": 0,
    }
    with ThreadPoolExecutor(max_workers=3) as workers:
        for n in range(1, 8):
            for sample in range(27):
                mode = sample % 3
                entries = {
                    0: (0, 0, -3, -2, -1, 1, 2, 3),
                    1: (0, 0, 0, 1, 2, 3),
                    2: (0, 0, 0, -1, -2, -3),
                }[mode]
                matrix = [
                    [Fraction(rng.choice(entries), rng.randint(1, 3)) for _ in range(n)]
                    for _ in range(n)
                ]
                data = sparse(matrix)
                bound = PowerBounds(data, 9)
                norms = dense_norms(matrix, 9)
                max_abs = dense_norms([[abs(x) for x in row] for row in matrix], 9)
                for q in range(1, 10):
                    assert bound.lower[q] <= norms[q] <= bound.upper(q)[0] == max_abs[q]
                    result["sign_majorant_component_comparisons"] += 1
                for time in (0, Fraction(1, 30), Fraction(2, 5), Fraction(5, 3), 4):
                    budget_lower, budget_upper = bound.plans(
                        time, threshold_sets[sample % 3], probe_budget=0,
                    )
                    exact = exhaustive(norms, Fraction(time), threshold_sets[sample % 3], 8)
                    assert budget_lower <= exact <= budget_upper
                    result["budget_bracket_comparisons"] += 1
                    before = len(bound.evaluated)
                    bound.plans(time, threshold_sets[sample % 3], probe_budget=1)
                    assert len(bound.evaluated) - before <= 1
                    lo, hi = bound.plans(time, threshold_sets[sample % 3], map_columns=workers.map)
                    assert lo == hi == exact, (matrix, time, exact, lo, hi)
                    if len(bound.evaluated) < n:
                        result["certified_without_all_columns"] += 1
                    if mode == 0 and any(bound.lower[q] != bound.upper(q)[0] for q in range(1, 10)):
                        result["certified_signed_with_unresolved_norms"] += 1
                    result["dense_plan_comparisons"] += 1
                if mode:
                    assert not bound.evaluated
                    result["nonnegative_or_nonpositive_columns_probed"] += len(bound.evaluated)
                bound.refine(range(n), workers.map)
                assert all(bound.lower[q] == bound.upper(q)[0] == norms[q] for q in range(1, 10))
                assert bound.prefix_passes == 9 * n

        # A nilpotent signed matrix with strictly positive absolute-majorant growth.
        nilpotent = [[1, -1, 0], [1, -1, 0], [0, 0, 0]]
        cache = PowerBounds(sparse(nilpotent), 9)
        grid = [(1, Fraction(1))]
        assert cache.upper(2)[0] == 4 and dense_norms(nilpotent, 9)[2:] == [0] * 8
        assert cache.plans(8, grid, probe_budget=0) == (Plan(1, 2, 1, 1), Plan(16, 0, 1, 16))
        assert cache.plans(8, grid, map_columns=workers.map) == (Plan(1, 2, 1, 1),) * 2
        assert len(cache.evaluated) == 2
        result["witnesses_checked"] += 1

        # First norm alone certifies a signed plan while higher norms still have a gap.
        cache = PowerBounds(sparse(nilpotent), 9)
        assert cache.plans(Fraction(1, 16), grid) == (Plan(1, 0, 1, 1),) * 2
        assert cache.upper(2)[0] > cache.lower[2] and not cache.evaluated
        result["witnesses_checked"] += 1

        # Every unseen column keeps the conservative plan at baseline work.
        for n in (2, 4, 8, 12):
            signed = [[1] * (n // 2) + [-1] * (n // 2) for _ in range(n)]
            cache = PowerBounds(sparse(signed), 3)
            lo, hi = cache.plans(8, grid, max_pass=2, probe_budget=n - 1)
            assert len(cache.evaluated) == n - 1 and lo.work == 1 and hi.work == 8 * n
            assert cache.plans(8, grid, max_pass=2) == (Plan(1, 2, 1, 1),) * 2
            assert len(cache.evaluated) == n
            result["witnesses_checked"] += 1

        # The identity requires no higher-power cache.
        identity = (Plan(0, 0, 0, 1),) * 2
        assert PowerBounds(sparse(nilpotent), 1).plans(0, grid) == identity
        assert PowerBounds(sparse([[0]]), 1).plans(8, grid) == identity

        # An exact threshold boundary with duplicate sparse entries.
        cache = PowerBounds(SparseMatrix(2, [(0, 0, 1), (0, 0, -2), (1, 1, 1)]), 1)
        assert cache.plans(Fraction(2, 3), [(1, Fraction(1, 3))], max_pass=1) == (
            Plan(2, 0, 1, 2),
        ) * 2
        result["witnesses_checked"] += 1
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
