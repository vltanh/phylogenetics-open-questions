"""Independent exact checks for the parametric near-optimal solver."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from json import dumps, loads
from pathlib import Path
from random import Random

from solver import Edge, Graph, NearOptimal, box, envelope_at, linear_alignment, optimum_diagram, restrict_departures, vertices


def value(form, point):
    return sum(x * y for x, y in zip(form, (1, *point), strict=True))


def independent_vertices(halfspaces, dimension):
    if dimension == 1:
        points = {(-Fraction(c, a),) for c, a in halfspaces if a}
    elif dimension == 2:
        points = set()
        for (c, a, b), (f, d, e) in combinations(halfspaces, 2):
            determinant = a * e - d * b
            if determinant:
                points.add(((b * f - e * c) / Fraction(determinant),
                            (d * c - a * f) / Fraction(determinant)))
    else:
        raise ValueError("Independent replay covers one and two parameters")
    return {p for p in points if all(value(form, p) <= 0 for form in halfspaces)}


@lru_cache(maxsize=None)
def paths(graph, node):
    if node == graph.sink:
        return ((),)
    return tuple((edge, *tail) for edge in graph.edges[node] for tail in paths(graph, edge.target))


def path_data(graph):
    result = []
    for path in paths(graph, graph.source):
        form = tuple(sum(edge.cost[j] for edge in path) for j in range(graph.dimension + 1))
        result.append((path, form))
    return result


def audited_regions(baseline, candidates, domain, slack, multiplier, counters, test_points=()):
    diagram = optimum_diagram(baseline, domain)
    query = NearOptimal(candidates, diagram, slack, multiplier)
    base_paths = path_data(baseline)
    all_forms = set(form for _, form in base_paths)
    exact = {}
    counters["baseline_oracle_calls"] += diagram.oracle_calls
    counters["baseline_paths"] += len(base_paths)
    counters["diagrams"] += 1
    checks = set(test_points) | set(diagram.support)
    for point in checks:
        assert envelope_at(diagram, point) == min(value(form, point) for form in all_forms)
        counters["envelope_values"] += 1
    for path, form in path_data(candidates):
        rows = tuple(tuple(x - multiplier * y - z for x, y, z in zip(form, base, slack, strict=True))
                     for base in all_forms)
        expected = independent_vertices((*domain, *rows), baseline.dimension)
        observed = set(vertices(query.region(form), baseline.dimension))
        assert expected == observed
        assert bool(expected) == bool(query.witnesses(form))
        counters["candidate_regions"] += 1
        if expected:
            exact[path] = form
            counters["qualifying_regions"] += 1

    reported = list(query.paths())
    assert len(reported) == len(exact) and dict(reported) == exact
    labels = [{edge.label for edge in path if edge.label is not None} for path in exact]
    possible = set.union(*labels) if labels else set()
    mandatory = set.intersection(*labels) if labels else set()
    assert query.possible_labels() == possible
    for label in possible:
        assert query.can_avoid(label) == (label not in mandatory)
    counters["column_support_checks"] += len(possible)
    return diagram, query


def random_dag(random, dimension):
    nodes = random.randint(2, 6)
    rows = []
    for i in range(nodes):
        edges = []
        for j in range(i + 1, nodes):
            if j != i + 1 and random.randrange(2):
                continue
            for serial in range(1 + (random.randrange(6) == 0)):
                form = tuple(Fraction(random.randint(-4, 6), random.randint(1, 3)) for _ in range(dimension + 1))
                edges.append(Edge(j, form, (i, j, serial)))
        rows.append(edges)
    return Graph(rows)


def reference_departures(path, reference):
    ref = {}
    pos = (0,) * len(path[0].label)
    for edge in reference:
        ref[pos] = edge.label
        pos = tuple(n + (i >= 0) for n, i in zip(pos, edge.label, strict=True))
    result = 0
    pos = (0,) * len(pos)
    for edge in path:
        if pos in ref and edge.label != ref[pos]:
            result += 1
        pos = tuple(n + (i >= 0) for n, i in zip(pos, edge.label, strict=True))
    return result


def direct_alignment_score(sequences, path, match, mismatch, gap):
    counts = Counter()
    for edge in path:
        column = tuple(None if index == -1 else row[index] for row, index in zip(sequences, edge.label, strict=True))
        for left, right in combinations(column, 2):
            if left is None or right is None:
                if (left is not None) or (right is not None):
                    counts["gap"] += 1
            else:
                counts["match" if left == right else "mismatch"] += 1
    return tuple(a * counts["match"] + b * counts["mismatch"] + c * counts["gap"]
                 for a, b, c in zip(match, mismatch, gap, strict=True))


def focus_case(counters):
    raw = loads((Path(__file__).parent / "example.json").read_text())
    sequences, match, mismatch, gap = (raw[key] for key in ("sequences", "match", "mismatch", "gap"))
    overrides = {tuple(row["letters"]): row["form"] for row in raw["substitutions"]}
    graph = linear_alignment(sequences, match, mismatch, gap, substitutions=overrides)
    domain = box(raw["bounds"])
    diagram, query = audited_regions(graph, graph, domain, (Fraction(11, 2), 0, 0), 1, counters)
    case = (1, 1, 4, 6, 2)
    form = next(form for path, form in query.paths() if tuple(edge.move for edge in path) == case)
    excess = lambda p: value(form, p) - envelope_at(diagram, p)
    boundary = [p for p in diagram.support if any(c in (0, 2) for c in p)]
    assert form == (8, 2, 1) and min(map(excess, diagram.support)) == 5 and min(map(excess, boundary)) == 6
    hull = vertices(query.region(form), 2)
    assert len(hull) == 6 and all(0 < coordinate < 2 for vertex in hull for coordinate in vertex)
    assert query.witnesses(form) == [(1, 1), (Fraction(5, 4), Fraction(3, 2)), (Fraction(4, 3), Fraction(4, 3))]
    return {"moves": case, "minimum_excess": 5, "minimum_boundary_excess": 6,
            "validity_vertices": [[str(x) for x in point] for point in hull],
            "support_vertices": len(diagram.support)}


def replay():
    random = Random(19972)
    counters = Counter()
    for case in range(52):
        dimension = 1 if case % 4 == 0 else 2
        graph = random_dag(random, dimension)
        domain = box([(-1, 2)] * dimension)
        if dimension == 2 and case % 3 == 0:
            domain += ((-1, 2, -1),)
        if case == 1:
            domain += ((0, 1, -1), (0, -1, 1))
        if case == 2:
            domain = box([(1, 1), (0, 0)])
        points = [p for p in product((Fraction(-1), Fraction(2, 5), Fraction(1), Fraction(2)), repeat=dimension)
                  if all(value(row, p) <= 0 for row in domain)]
        tau = (Fraction(case % 7, 3), *(Fraction(random.randint(-2, 2), 5) for _ in range(dimension)))
        audited_regions(graph, graph, domain, tau, Fraction(case % 6, 3), counters, points)

    for case in range(24):
        sequences = tuple("".join(random.choice("AB") for _ in range(random.randint(1, 2)))
                          for i in range(random.choice((2, 3))))
        match = (-2, 1, 0)
        mismatch = (random.randint(-1, 2), 0, 1)
        gap = (case % 3, 1, 0)
        graph = linear_alignment(sequences, match, mismatch, gap)
        baseline_paths = path_data(graph)
        reference, _ = random.choice(baseline_paths)
        candidates = restrict_departures(graph, [edge.move for edge in reference], case % 3)
        candidate_masks = {tuple(edge.move for edge in path if edge.move is not None)
                           for path, _ in path_data(candidates)}
        intended = set()
        for path, form in baseline_paths:
            assert direct_alignment_score(sequences, path, match, mismatch, gap) == form
            if reference_departures(path, reference) == case % 3:
                intended.add(tuple(edge.move for edge in path))
            counters["reference_departure_checks"] += 1
        assert candidate_masks == intended
        audited_regions(graph, candidates, box(((0, 2), (0, 1))), (case % 3 + 1, 0, 0), 1, counters)

    graph = Graph([[Edge(1, (0, 0)), Edge(1, (0, 1), (1,))],
                   [Edge(2, (0, 0)), Edge(2, (1, -1), (2,))], []])
    _, query = audited_regions(graph, graph, box(((0, 1),)), (0, 0), 1, counters)
    assert query.possible_labels() == {(1,), (2,)}
    assert all(not any(e.label == (1,) for e in p) or not any(e.label == (2,) for e in p)
               for p, _ in query.paths())

    graph = Graph([[Edge(1, cost, (i,)) for i, cost in enumerate(
        ((0, 1, 0, 0), (2, -1, 0, 0), (0, 0, 1, 0), (2, 0, -1, 0),
         (0, 0, 0, 1), (2, 0, 0, -1), (Fraction(6, 5), 0, 0, 0)))], []])
    diagram = optimum_diagram(graph, box(((0, 2),) * 3))
    query = NearOptimal(graph, diagram, (Fraction(1, 4), 0, 0, 0))
    candidate = graph.edges[0][-1]
    assert query.witnesses(candidate.cost) == [(1, 1, 1)]
    assert set(vertices(query.region(candidate.cost), 3)) == set(product((Fraction(19, 20), Fraction(21, 20)), repeat=3))
    focus = focus_case(counters)
    return {**counters, "interior_alignment": focus, "three_parameter_center_witness": [1, 1, 1]}


if __name__ == "__main__":
    print(dumps(replay(), indent=2))
