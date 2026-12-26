"""Exact positive-coincidence construction for discrepancies with one positive coordinate.

The graph condition and output certificates use exact rationals. No LP solver is used.
All zero discrepancies are allowed. A single common sign change is also allowed.
"""
from fractions import Fraction as Q


def solve_square(matrix, rhs):
    """Exact Gaussian elimination; callers supply a nonsingular square system."""
    n = len(rhs)
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if rows[r][col]), None)
        if pivot is None:
            raise ValueError("singular stationary system")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [v / scale for v in rows[col]]
        for r in range(n):
            if r != col:
                scale = rows[r][col]
                rows[r] = [a - scale * b for a, b in zip(rows[r], rows[col])]
    return [row[-1] for row in rows]


def positive_coincidence(model):
    """Return a positive witness or a separating taxon cut when the class applies."""
    es = model.equal_splits()
    difference = {c: {x: es[c][x] - model.fp_rows[c][x] for x in model.taxa}
                  for c in model.clusters}
    active = [c for c in model.clusters if any(difference[c].values())]
    orientation = next((sign for sign in (1, -1) if all(
        sum(sign * value > 0 for value in difference[c].values()) == 1
        for c in active)), None)
    if orientation is None:
        return {"covered": False,
                "reason": "No common orientation gives every nonzero discrepancy a single positive coordinate."}
    source = {c: next(x for x in model.taxa if orientation * difference[c][x] > 0)
              for c in active}
    amplitude = {c: Q(1) + orientation * difference[c][source[c]] for c in active}
    probability = {c: {x: (Q(x == source[c]) - orientation * difference[c][x] / amplitude[c])
                        for x in model.taxa} for c in active}
    graph = {x: set() for x in model.taxa}
    outgoing = {x: [] for x in model.taxa}
    for c in active:
        assert sum(probability[c].values()) == 1
        assert all(v >= 0 for v in probability[c].values())
        outgoing[source[c]].append(c)
        graph[source[c]].update(x for x in model.taxa if probability[c][x] > 0)

    # Reachability supplies both components and a directly checkable separating cut.
    reach = {}
    for x in model.taxa:
        seen, todo = {x}, [x]
        while todo:
            y = todo.pop()
            for z in graph[y] - seen:
                seen.add(z)
                todo.append(z)
        reach[x] = seen
    for c in active:
        x = source[c]
        for y in model.taxa:
            if probability[c][y] > 0 and x not in reach[y]:
                cut = reach[y]
                coefficients = {d: sum((orientation * difference[d][z] for z in cut), Q(0))
                                for d in model.clusters}
                assert all(v <= 0 for v in coefficients.values()) and coefficients[c] < 0
                return {"covered": True, "orientation": orientation,
                        "exists_positive_coincidence": False,
                        "separating_taxa": sorted(cut),
                        "strict_cluster": sorted(c),
                        "clusters": [sorted(d) for d in model.clusters],
                        "cut_discrepancies": [str(coefficients[d]) for d in model.clusters]}

    remaining = set(model.taxa)
    components = []
    for x in model.taxa:
        if x in remaining:
            component = [y for y in model.taxa if y in reach[x] and x in reach[y]]
            components.append(component)
            remaining.difference_update(component)
    stationary = {}
    for component in components:
        n = len(component)
        # Lazy transition guarantees a denominator even at isolated taxa.
        transition = [[(Q(x == y) + sum((probability[c][y] for c in outgoing[x]), Q(0)))
                       / (1 + len(outgoing[x])) for y in component] for x in component]
        assert all(sum(row) == 1 for row in transition)
        equations = [[transition[j][i] - Q(i == j) for j in range(n)] for i in range(n)]
        equations[-1] = [Q(1)] * n
        mass = solve_square(equations, [Q(0)] * (n - 1) + [Q(1)])
        assert all(v > 0 for v in mass)
        assert all(sum((transition[j][i] * mass[j] for j in range(n)), Q(0)) == mass[i]
                   for i in range(n))
        stationary.update(zip(component, mass))
    weights = dict.fromkeys(model.clusters, Q(1))
    for c in active:
        weights[c] = stationary[source[c]] / ((1 + len(outgoing[source[c]])) * amplitude[c])
    p, e = model.scores(weights)
    assert p == e and all(value > 0 for value in weights.values())
    return {"covered": True, "orientation": orientation,
            "exists_positive_coincidence": True, "components": components,
            "clusters": [sorted(c) for c in model.clusters],
            "positive_weights": [str(weights[c]) for c in model.clusters],
            "common_scores": {x: str(p[x]) for x in model.taxa}}


def rank_three_balance(model, weights):
    """Direct fixed-weight condition using only pair membership and triple centers."""
    if any(len(c) > 3 for c in model.clusters):
        return {"covered": False}
    outflow = dict.fromkeys(model.taxa, Q(0))
    inflow = dict.fromkeys(model.taxa, Q(0))
    triples = []
    for c in model.clusters:
        if len(c) != 3:
            continue
        edges = [d for d in model.clusters if len(d) == 2 and d < c]
        if len(edges) not in (1, 2):
            continue
        if len(edges) == 1:
            center = next(iter(c - edges[0]))
        else:
            center = next(iter(edges[0] & edges[1]))
        other = c - {center}
        outflow[center] += 2 * weights[c]
        for x in other:
            inflow[x] += weights[c]
        triples.append({"cluster": sorted(c), "center": center,
                        "destinations": sorted(other)})
    discrepancy = {x: (outflow[x] - inflow[x]) / 12 for x in model.taxa}
    return {"covered": True, "scores_equal": outflow == inflow,
            "triples": triples,
            "outflow": {x: str(outflow[x]) for x in model.taxa},
            "inflow": {x: str(inflow[x]) for x in model.taxa},
            "ES_minus_FP": {x: str(discrepancy[x]) for x in model.taxa}}
