#!/usr/bin/env python3
"""Compare against literal projected gap runs and exhaustive common suffixes."""

from functools import cache
from random import Random

from solver import LEFT, MATCH, MOVES, RIGHT, Costs, Merge, Profile


@cache
def paths(m, n):
    if not m and not n:
        return ((),)
    return tuple(((di, dj),) + suffix
                 for di, dj in MOVES if di <= m and dj <= n
                 for suffix in paths(m - di, n - dj))


def projected_cost(merge, path):
    """Independently materialize pair projections and score complete gap runs."""
    a, b = [], []
    i = j = 0
    for di, dj in path:
        a.append(tuple(row[i] if di else "-" for row in merge.left.rows))
        b.append(tuple(row[j] if dj else "-" for row in merge.right.rows))
        i, j = i + di, j + dj
    total = 0
    for pair in merge.pairs:
        u, v = pair
        projection = [(left[u], right[v]) for left, right in zip(a, b, strict=True)
                      if left[u] != "-" or right[v] != "-"]
        events = [RIGHT if x == "-" else LEFT if y == "-" else MATCH
                  for x, y in projection]
        x = y = 0
        for k, event in enumerate(events):
            total += merge.costs.base(pair, x, y, event)
            if event != MATCH and (k == 0 or events[k - 1] != event):
                total += merge.costs.open(pair, x, y, event)
            x += event != RIGHT
            y += event != LEFT
            if event != MATCH and (k + 1 == len(events) or events[k + 1] != event):
                total += merge.costs.close(pair, x, y, event)
    return total


def prefix_state(merge, path):
    i = j = value = 0
    shape = merge.initial()
    for di, dj in path:
        shape, increment = merge.advance(i, j, shape, (di, dj))
        i, j, value = i + di, j + dj, value + increment
    return shape, value


def window(sequence, index):
    return any(all(c in "AILV" for c in sequence[k:k + 2])
               for k in range(max(0, index - 1), min(index + 1, len(sequence) - 1)))


def sample_costs(left, right):
    """Synthetic position support and a hydrophobic run bonus on gap boundaries."""
    a = [row.replace("-", "") for row in left.rows]
    b = [row.replace("-", "") for row in right.rows]

    def base(pair, x, y, event):
        u, v = pair
        if event == MATCH:
            consistency = (3 * u + v + 2 * x + y) % 8
            return (0 if a[u][x] == b[v][y] else 5) - consistency
        return (u + 2 * v + x + y) % 6 - 1

    def boundary(pair, x, y, event, offset):
        u, v = pair
        row, position = (a[u], x) if event == LEFT else (b[v], y)
        return 1 + 4 * window(row, position + offset) - (2 * x + y + u + v) % 3

    return Costs(base, lambda *args: boundary(*args, 0), lambda *args: boundary(*args, -1))


def random_profile(rng):
    width = rng.randrange(5)
    height = rng.randint(1, 3)
    columns = []
    for _ in range(width):
        column = [rng.choice("--ALVF") for _ in range(height)]
        if all(c == "-" for c in column):
            column[rng.randrange(height)] = "A"
        columns.append(column)
    return Profile(tuple("".join(column[u] for column in columns) for u in range(height)))


def verify_generated():
    rng = Random(775)
    comparisons = 0
    strict = 0
    for _ in range(140):
        a, b = random_profile(rng), random_profile(rng)
        m, n = a.length, b.length
        merge = Merge(a, b, sample_costs(a, b))
        optimum = min(projected_cost(merge, path) for path in paths(m, n))
        for prune in (False, True):
            actual, path = merge.solve(prune=prune)
            assert actual == optimum == projected_cost(merge, path)
        for i in range(m + 1):
            for j in range(n + 1):
                prefixes = {}
                for path in paths(i, j):
                    shape, value = prefix_state(merge, path)
                    if shape not in prefixes or value < prefixes[shape][1]:
                        prefixes[shape] = path, value
                for s, (p, cp) in prefixes.items():
                    for t, (q, cq) in prefixes.items():
                        if s == t:
                            continue
                        exact, independent = merge.shared_excess(i, j, s, t)
                        literal = max(projected_cost(merge, p + u) - cp
                                      - projected_cost(merge, q + u) + cq
                                      for u in paths(m - i, n - j))
                        assert exact == literal <= independent
                        comparisons += 1
                        strict += exact < independent
    assert strict > 0
    print(f"140 synthetic profile pairs, {comparisons} directed suffix comparisons, "
          f"{strict} strict improvements over independent pair maxima")


def verify_witness():
    g, h = 3, 5
    costs = Costs(lambda *args: 0, lambda *args: g, lambda *args: h)
    step_l, step_r = MOVES[:2]
    for k in range(1, 9):
        a = Profile(("A-A",) * k + ("-AA",) * k)
        b = Profile(("A-A",) * k + ("-AA",) * k)
        merge = Merge(a, b, costs)
        s, cp = prefix_state(merge, (step_r, step_l, step_l, step_r))
        t, cq = prefix_state(merge, (step_l, step_r, step_r, step_l))
        assert cp == cq
        assert sum(x != y for x, y in zip(s, t, strict=True)) == 2 * k**2
        assert merge.shared_excess(2, 2, s, t) == (0, 2 * k**2 * (g + h))
        assert all(projected_cost(merge, (step_r, step_l, step_l, step_r) + u)
                   == projected_cost(merge, (step_l, step_r, step_r, step_l) + u)
                   for u in paths(1, 1))
    print("strict two-anchor family checked for 1 through 8 copies")


if __name__ == "__main__":
    verify_witness()
    verify_generated()
