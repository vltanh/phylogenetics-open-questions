"""Exact posterior checks and the paired score summaries from the reference run."""

from collections import defaultdict, Counter
import csv
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from statistics import mean, median


STEPS = ((1, 1), (1, 0), (0, 1))
TRANSITIONS = ((F(1, 2), F(1, 4), F(1, 4)),
               (F(3, 4), F(1, 4), F(0)),
               (F(3, 4), F(0), F(1, 4)))
ENDPOINTS = (F(4, 5), F(1, 10), F(1, 10))


def marked_history(n, m, emissions, local):
    """Enumerate marked valid paths, independently of the two grid recurrences."""
    totals = defaultdict(F)

    def walk(i, j, previous, weight, matches):
        if previous is not None and (local or (i, j) == (n, m)):
            complete = weight * ENDPOINTS[previous]
            totals["Z"] += complete
            for match in matches:
                totals[match] += complete
        for k, (di, dj) in enumerate(STEPS):
            p, q = i + di, j + dj
            transition = ENDPOINTS[k] if previous is None else TRANSITIONS[previous][k]
            if p <= n and q <= m and transition:
                emitted = emissions[p, q] if k == 0 else 1
                marks = (*matches, (p, q)) if k == 0 else matches
                walk(p, q, k, weight * transition * emitted, marks)

    starts = product(range(n + 1), range(m + 1)) if local else [(0, 0)]
    for i, j in starts:
        walk(i, j, None, F(1), ())
    return totals


def grid(n, m, emissions, local):
    f = defaultdict(F)
    b = defaultdict(F)
    points = list(product(range(n + 1), range(m + 1)))
    for i, j in points:
        for k, (di, dj) in enumerate(STEPS):
            p, q = i - di, j - dj
            if p < 0 or q < 0:
                continue
            head = ENDPOINTS[k] if local or (p, q) == (0, 0) else 0
            step = sum(f[h, p, q] * TRANSITIONS[h][k] for h in range(len(STEPS)))
            f[k, i, j] = (emissions[i, j] if k == 0 else 1) * (head + step)
    for i, j in reversed(points):
        for k in range(len(STEPS)):
            tail = ENDPOINTS[k] if local or (i, j) == (n, m) else 0
            for h, (di, dj) in enumerate(STEPS):
                p, q = i + di, j + dj
                if p <= n and q <= m:
                    emitted = emissions[p, q] if h == 0 else 1
                    tail += TRANSITIONS[k][h] * emitted * b[h, p, q]
            b[k, i, j] = tail
    z = sum(f[k, i, j] * ENDPOINTS[k]
            for i, j in points if local or (i, j) == (n, m)
            for k in range(len(STEPS)))
    return {"Z": z, **{(i, j): f[0, i, j] * b[0, i, j]
                      for i, j in points if i > 0 and j > 0}}


def check_grid():
    cases = 0
    for n, m in product(range(1, 5), repeat=2):
        for profile in (F(0), F(1, 3), F(1), F(7, 5), F(2)):
            emissions = {(i, j): profile if (i + j) % 2 == 0 else F(2)
                         for i, j in product(range(1, n + 1), range(1, m + 1))}
            for local in (False, True):
                direct = marked_history(n, m, emissions, local)
                assert all(direct[key] == value
                           for key, value in grid(n, m, emissions, local).items())
                cases += 1
    single = {(1, 1): F(1)}
    global1 = grid(1, 1, single, False)
    local1 = grid(1, 1, single, True)
    assert global1[(1, 1)] == global1["Z"]
    assert 0 < local1[(1, 1)] < local1["Z"]
    double = {point: F(1) for point in product((1, 2), repeat=2)}
    global2 = grid(2, 2, double, False)
    local2 = grid(2, 2, double, True)
    assert global2[(1, 2)] / global2["Z"] < local2[(1, 2)] / local2["Z"]
    print(f"{cases} exact normalizer and all marked-cell comparisons")


def scores():
    path = Path(__file__).resolve().parents[1] / "benchmark/scores.csv"
    by_setting = defaultdict(dict)
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            setting = int(row["insertion_pairs"]), int(row["local_boundary"])
            family = row["family"]
            assert family not in by_setting[setting]
            values = F(row["sp"]), F(row["tc"])
            assert all(0 <= number <= 1 for number in values)
            by_setting[setting][family] = values
    assert set(by_setting) == set(product((1, 2), (0, 1)))
    family_set = set(by_setting[1, 0])
    assert len(family_set) == 49 and all(set(table) == family_set for table in by_setting.values())
    for gaps in (1, 2):
        global_, local = by_setting[gaps, 0], by_setting[gaps, 1]
        for i, score in enumerate(("SP", "TC")):
            differences = [local[case][i] - global_[case][i] for case in family_set]
            counts = Counter((delta > 0) - (delta < 0) for delta in differences)
            print(f"{gaps} insertion pair(s), {score}: "
                  f"{float(100 * mean(row[i] for row in global_.values())):.2f} -> "
                  f"{float(100 * mean(row[i] for row in local.values())):.2f}, "
                  f"delta {float(100 * mean(differences)):+.2f}, "
                  f"median {float(100 * median(differences)):+.2f}, "
                  f"W/T/L {counts[1]}/{counts[0]}/{counts[-1]}")


if __name__ == "__main__":
    check_grid()
    scores()
