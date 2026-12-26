"""Robust family bounds from the published conflict and point-estimate tables."""

from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

DIR = Path(__file__).resolve().parent


def certificates(drop_generic):
    rows = (DIR / 'paired.tsv').read_text().splitlines()[2:]
    families = {tuple(row.split()[:2]) for row in rows}
    groups = Counter()
    for line in (DIR / 'conflicts.tsv').read_text().splitlines()[2:]:
        db, names, flag, total, missed, forced = line.split()
        support = frozenset((db, name) for name in names.split(','))
        assert flag in ('0', '1') and len(support) >= 2 and support <= families
        assert 0 <= int(forced) <= int(missed) <= int(total)
        if int(forced) > 0 and not (drop_generic and flag == '1'):
            groups[support] += int(forced)
    return groups


def remaining(groups, omitted):
    return sum(cost for support, cost in groups.items() if support.isdisjoint(omitted))


def components(groups):
    parts = []
    for support in groups:
        touched = [v for v in parts if not v.isdisjoint(support)]
        parts = [v for v in parts if v.isdisjoint(support)] + [support.union(*touched)]
    assert all(a.isdisjoint(b) for a, b in combinations(parts, 2))
    assert all(sum(s <= v for v in parts) == 1 for s in groups)
    return parts


def local_curve(vertices, groups):
    vertices = tuple(sorted(vertices))
    return [min((remaining(groups, omitted), omitted)
                for omitted in combinations(vertices, budget))
            for budget in range(len(vertices)+1)]


def combine(left, right):
    curve = []
    for q in range(len(left) + len(right) - 1):
        curve.append(min((a+b, u+v)
                         for i, (a, u) in enumerate(left) if 0 <= q-i < len(right)
                         for b, v in (right[q-i],)))
    return curve


def curve(groups):
    result = [(0, ())]
    for vertices in components(groups):
        local = {s: w for s, w in groups.items() if s <= vertices}
        result = combine(result, local_curve(vertices, local))
    for budget, (value, omitted) in enumerate(result):
        assert len(set(omitted)) == len(omitted) == budget
        assert remaining(groups, omitted) == value
    values = [v for v, _ in result]
    assert values == sorted(values, reverse=True)
    return values


def check_by_branching(groups, values):
    """Branch on whether a family is omitted, keeping uncovered singleton costs."""
    @cache
    def solve(edges, q):
        if q == 0 or not any(s for s, _ in edges):
            return sum(w for _, w in edges)
        vertex = min(x for s, _ in edges for x in s)
        taken = tuple((s, w) for s, w in edges if vertex not in s)
        kept = tuple((s-{vertex}, w) for s, w in edges)
        return min(solve(taken, q-1), solve(kept, q))

    costs = [0]
    for vertices in components(groups):
        edges = tuple((s, w) for s, w in groups.items() if s <= vertices)
        table = [solve(edges, i) for i in range(len(vertices)+1)]
        updated = [values[0]+1]*(len(costs)+len(vertices))
        for i, a in enumerate(costs):
            for j, b in enumerate(table):
                updated[i+j] = min(updated[i+j], a+b)
        costs = updated
    assert costs == values


def verify():
    budgets = (0, 1, 5, 10, 20, 40, 60, 61, 62, 63)
    for drop, expected in (
        (False, [52298, 29522, 14764, 8341, 3747, 430, 5, 3, 1, 0]),
        (True, [52038, 29262, 14504, 8081, 3487, 373, 3, 1, 0, 0]),
    ):
        groups = certificates(drop)
        values = curve(groups)
        check_by_branching(groups, values)
        assert [values[q] for q in budgets] == expected
        assert values.index(0) == (62 if drop else 63)
        print('Exclude generic labels' if drop else 'All groups', dict(zip(budgets, expected)))


if __name__ == '__main__':
    verify()
