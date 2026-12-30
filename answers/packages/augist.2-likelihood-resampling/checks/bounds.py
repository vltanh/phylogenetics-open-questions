"""Finite probability bounds by exact linear optimization with witnesses."""
from fractions import Fraction as F
from itertools import product

from finite import product_row, rational, topology_frequencies, species_tips


def maximize(objective, equations):
    """Solve equality-form programs in nonnegative variables by Bland pivots."""
    cost = list(map(rational, objective))
    n, m = len(cost), len(equations)
    original = [list(map(rational, row)) + [rational(rhs)] for row, rhs in equations]
    if any(len(row) != n+1 for row in original):
        raise ValueError("unequal dimensions")
    table = []
    for i, values in enumerate(original):
        row = values if values[-1] >= 0 else [-x for x in values]
        slack = [F(i == j) for j in range(m)]
        table.append(row[:-1] + slack + [row[-1]])
    basis = list(range(n, n+m))

    def pivot(i, j):
        table[i] = [v / table[i][j] for v in table[i]]
        basis[i] = j
        for k, row in enumerate(table):
            if k != i and row[j]:
                table[k] = [x - row[j]*y for x, y in zip(row, table[i])]

    def optimize(weights):
        while True:
            active = [(weights[b], row) for b, row in zip(basis, table) if weights[b]]
            j = next((j for j, w in enumerate(weights)
                      if j not in basis and w > sum(v*row[j] for v, row in active)), None)
            if j is None:
                return sum(weights[b]*row[-1] for b, row in zip(basis, table))
            choices = [(row[-1]/row[j], b, i)
                       for i, (row, b) in enumerate(zip(table, basis)) if row[j] > 0]
            if not choices:
                raise ArithmeticError("unbounded program")
            pivot(min(choices)[-1], j)

    if optimize([F(0)]*n + [F(-1)]*m):
        return None
    for i in reversed(range(m)):
        if basis[i] < n:
            continue
        j = next((j for j in range(n) if table[i][j] and j not in basis), None)
        if j is not None:
            pivot(i, j)
        else:
            table.pop(i)
            basis.pop(i)
    optimum = optimize(cost)
    answer = [F(0)]*n
    for b, row in zip(basis, table):
        answer[b] = row[-1]
    assert all(x >= 0 for x in answer)
    assert optimum == sum(x*y for x, y in zip(answer, cost))
    assert all(sum(x*y for x, y in zip(answer, row)) == row[-1] for row in original)
    # The surviving artificial columns carry the same row operations as the constraints.
    prices = tuple((1 if original[i][-1] >= 0 else -1) * sum(
        (cost[b] * row[n+i] for b, row in zip(basis, table)), start=F(0)) for i in range(m))
    assert all(sum(y*row[j] for y, row in zip(prices, original)) >= cost[j] for j in range(n))
    assert sum(y*row[-1] for y, row in zip(prices, original)) == optimum
    return optimum, tuple(answer), prices


def event_interval(study, vector, topology=None, clade=None):
    """Sharp bounds over all couplings of the given locus marginals."""
    if topology is not None and clade is not None:
        raise ValueError("choose one event")
    if clade is not None:
        names = set(species_tips(study.panel[0][1]))
        if len(set(clade)) != len(clade) or len(clade) < 2 or not set(clade) < names:
            raise ValueError("expected a nontrivial proper clade on the panel")
        key = tuple(sorted(clade))
        selected = {t for t, groups in study.clade_map.items() if key in groups}
        event = {"clade": list(key)}
    elif topology is not None:
        if topology not in study.clade_map:
            raise ValueError("unknown panel ID")
        selected = {topology}
        event = {"topology": topology}
    else:
        selected = {None}
        event = {"zero_likelihood": True}
    labels = tuple(name for name, _ in study.panel)
    blocks = list(product(*(range(len(locus)) for locus in study.loci)))
    cost = []
    for indices in blocks:
        row = product_row(tuple(vector(locus[j][0]) for j, locus in zip(indices, study.loci)))
        votes = topology_frequencies({row: F(1)}, labels)
        cost.append(sum((votes[t] for t in selected), start=F(0)))
    # The omitted final category at each locus is determined by unit total mass.
    equations = [([1] * len(blocks), F(1))]
    for i, locus in enumerate(study.loci):
        for j, (_, mass) in enumerate(locus[:-1]):
            equations.append(([int(block[i] == j) for block in blocks], mass))
    answer = {"event": event}
    for name, sign in (("lower", -1), ("upper", 1)):
        vertex = maximize([sign * x for x in cost], equations)
        if vertex is None:
            raise ArithmeticError("normalized marginal tables must admit the independent coupling")
        value, law, y = vertex
        y = iter(sign * coefficient for coefficient in y)
        offset = next(y)
        prices = [[next(y) for _ in locus[:-1]] + [F(0)] for locus in study.loci]
        # Recheck both certificates in the original, redundant marginal description.
        for i, locus in enumerate(study.loci):
            for j, (_, q) in enumerate(locus):
                assert sum(p for p, block in zip(law, blocks) if block[i] == j) == q
        for block, target in zip(blocks, cost):
            estimate = offset + sum(price[j] for j, price in zip(block, prices))
            assert sign * (estimate - target) >= 0
        bound = offset + sum(price[j] * q for price, locus in zip(prices, study.loci)
                             for j, (_, q) in enumerate(locus))
        assert bound == sign * value == sum(p * x for x, p in zip(cost, law))
        answer[name] = {
            "value": str(bound), "offset": str(offset),
            "potentials": [list(map(str, price)) for price in prices],
            "law": [{"indices": [j+1 for j in block], "weight": str(p)}
                    for p, block in zip(law, blocks) if p],
        }
    return answer
