"""Independent finite checks by path union and held-out sampling."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod

from coverage import at_coverage, coverage_curve, first_crossing


def pd_by_paths(edges, positions, root, rooted):
    selected = [root, *positions] if rooted else positions
    if not selected:
        return Q(0)
    adjacency = {selected[0]: []}
    for i, (u, v, _) in enumerate(edges):
        adjacency.setdefault(u, []).append((v, i))
        adjacency.setdefault(v, []).append((u, i))
    paths = {selected[0]: frozenset()}
    frontier = [selected[0]]
    for vertex in frontier:
        for neighbor, index in adjacency[vertex]:
            if neighbor not in paths:
                paths[neighbor] = paths[vertex] | {index}
                frontier.append(neighbor)
    used = set().union(*(paths[v] for v in selected))
    return sum((Q(edges[i][2]) for i in used), Q(0))


def enumerated_pd(edges, marks, root, rooted, depth):
    return [
        pd_by_paths(edges, [marks[i][0] for i in sample], root, rooted)
        for sample in combinations(range(len(marks)), depth)
    ]


def held_out_coverage(marks, depth):
    seen = []
    for i, (_, category) in enumerate(marks):
        available = [mark for j, mark in enumerate(marks) if i != j]
        seen.extend(
            any(label == category for _, label in subsample)
            for subsample in combinations(available, depth)
        )
    return Q(sum(seen), len(seen))


def check_curve(edges, marks, root, rooted):
    points = coverage_curve(edges, marks, root, rooted=rooted)
    assert all(a.coverage <= b.coverage for a, b in zip(points, points[1:]))
    for point in points:
        values = enumerated_pd(edges, marks, root, rooted, point.depth)
        assert point.mean == sum(values) / len(values)
        assert point.second == sum(x*x for x in values) / len(values)
        assert point.variance == sum((x-point.mean)**2 for x in values) / len(values)
        if point.depth < len(marks):
            assert point.coverage == held_out_coverage(marks, point.depth)
    assert points[0].mean == points[0].variance == points[-1].variance == 0
    return points


def check_crossing(edges, marks, root, rooted, target):
    n = len(marks)
    values = [[] for _ in range(n + 1)]
    for order in permutations(marks):
        seen = []
        for m, (_, category) in enumerate(order, 1):
            seen.append(category)
            s = sum(seen.count(c) == 1 for c in set(seen))
            d = sum(seen.count(c) == 2 for c in set(seen))
            if not d:
                estimate = 1 - Q(s, m)
            else:
                estimate = 1 - Q((m - 1) * s**2, m * ((m - 1) * s + 2*d))
            if estimate >= target:
                values[m].append(pd_by_paths(edges, [v for v, _ in order[:m]], root, rooted))
                break
    result = first_crossing(edges, marks, root, target, rooted=rooted)

    def compare(row, vals):
        assert row.probability == Q(len(vals), factorial(n))
        if not vals:
            assert row.mean is row.second is row.variance is None
            return
        assert row.mean == sum(vals) / len(vals)
        assert row.second == sum(v*v for v in vals) / len(vals)
        assert row.variance == sum((v - row.mean)**2 for v in vals) / len(vals)

    assert len(result.by_depth) == n + 1
    for row, vals in zip(result.by_depth, values):
        compare(row, vals)
    compare(result.success, [v for vals in values for v in vals])
    return result


def check_population():
    tips = (1, 2, 3)
    edges = [(0, v, v) for v in tips]
    p = {1: Q(1, 2), 2: Q(1, 3), 3: Q(1, 6)}
    for n in range(1, 5):
        pd = [Q(0)] * (n + 1)
        coverage = [Q(0)] * n
        for x in product(tips, repeat=n):
            w = prod(p[i] for i in x)
            for m, point in enumerate(coverage_curve(edges, zip(x, x), 0)):
                pd[m] += w * point.mean
                if m < n:
                    coverage[m] += w * point.coverage
        for m in range(n + 1):
            assert pd[m] == sum(i * (1 - (1 - p[i])**m) for i in tips)
            if m < n:
                assert coverage[m] == 1 - sum(y * (1-y)**m for y in p.values())


def main():
    edges = [(0, 1, Q(1, 2)), (1, 2, Q(3, 2)), (1, 3, 2), (3, 4, Q(5, 4))]
    # Marks at internal vertices, including separate observations at the same position.
    positions = [1, 1, 2, 4, 0]
    for prefix in range(1, len(positions) + 1):
        for labels in product(range(3), repeat=prefix):
            marks = list(zip(positions, labels))
            for rooted in (True, False):
                check_curve(edges, marks, 0, rooted)

    marks = list(zip(positions, "aabbc"))
    for rooted in (True, False):
        points = check_curve(edges, marks, 0, rooted)
        assert points[-1].coverage == Q(9, 10)
        for low, high in zip(points, points[1:]):
            if low.coverage == high.coverage:
                continue
            t = Q(2, 5)
            target = (1-t) * low.coverage + t * high.coverage
            mixture, = at_coverage(points, target)
            assert mixture.weight == t
            x = enumerated_pd(edges, marks, 0, rooted, low.depth)
            y = enumerated_pd(edges, marks, 0, rooted, high.depth)
            weighted = [(v, (1-t)/len(x)) for v in x] + [(v, t/len(y)) for v in y]
            mean = sum(v*w for v, w in weighted)
            assert mixture.mean == mean
            assert mixture.variance == sum((v-mean)**2*w for v, w in weighted)
        plateau = check_curve(edges, list(zip(positions, range(len(positions)))), 0, rooted)
        assert at_coverage(plateau, 0) == plateau
        assert plateau[-1].mean > plateau[0].mean == 0
    assert coverage_curve([], [(0, "a")], 0)[-1].mean == 0
    for invalid in ([(0, 1, 1), (0, 1, 2)], [(0, 1, -1)], [(1, 2, 1)]):
        try:
            coverage_curve(invalid, [(0, "a")], 0)
        except ValueError:
            pass
        else:
            raise AssertionError("expected a tree validation error")
    try:
        at_coverage(points, 2)
    except ValueError:
        pass
    else:
        raise AssertionError("expected a coverage range error")
    check_population()
    for rooted in (True, False):
        for word in ("a", "aa", "ab", "abc", "aab", "aaa", "aabbc", "aaabb", "aaabc"):
            sample = list(zip(positions, word))
            for target in (0, Q(1, 2), Q(5, 6), Q(9, 10), 1):
                check_crossing(edges, sample, 0, rooted, target)
        case = [(1, "a"), (2, "a"), (3, "b")]
        early = check_crossing(edges, case, 0, rooted, 1)
        assert early.failure_probability == Q(2, 3)
        assert early.by_depth[2].probability == Q(1, 3)
        assert early.success.mean == (2 if rooted else Q(3, 2))
        assert coverage_curve(edges, case, 0, rooted=rooted)[-1].coverage == Q(5, 6)
    for target in (Q(-1, 2), 2):
        try:
            first_crossing(edges, marks, 0, target)
        except ValueError:
            pass
        else:
            raise AssertionError("expected a target error")
    print("PD moments, sampling expectations and first crossings match finite enumeration.")


if __name__ == "__main__":
    main()
