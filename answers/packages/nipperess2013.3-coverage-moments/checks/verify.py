"""Independent finite checks by path union and held-out sampling."""

from fractions import Fraction as Q
from itertools import combinations, product

from coverage import at_coverage, coverage_curve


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
    print("Exact PD and coverage match independent finite enumeration.")


if __name__ == "__main__":
    main()
