"""Finite probability bounds by exact linear optimization with witnesses."""
from fractions import Fraction as F
from itertools import product

from discordance import probability, rational, same_support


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
    return optimum, tuple(answer)


def posterior_interval(a, b, lo, hi, cap, error, event, score, gamma=None):
    """Return attained extrema and their joint tables, or None if infeasible."""
    a, b = same_support(a, b)
    lo, hi = tuple(map(probability, lo)), tuple(map(probability, hi))
    event = set(event)
    cap, error = probability(cap), rational(error)
    n = len(a)
    if (len(lo) != n or len(hi) != n or not event <= set(range(n))
            or sum(lo[i] for i in event) <= 0 or cap == 1):
        raise ValueError("need consistent dimensions, a positive event and cap below one")
    index = list(product(range(3), range(n), range(n)))
    # Variables are scaled joint masses, reciprocal selection mass and slacks.
    off = len(index)
    rows = []
    slack_count = 0

    def add(coeff, reciprocal=0, rhs=0, inequality=False):
        nonlocal slack_count
        row = [rational(coeff(*triple)) for triple in index]
        row += [rational(reciprocal)] + [F(0)]*slack_count
        if inequality:
            row.append(F(1))
            slack_count += 1
        rows.append((row, F(rhs)))

    add(lambda z, t, y: 1, -1)
    add(lambda z, t, y: y in event, rhs=1)
    for i in range(n):
        add(lambda z, t, y: -(y == i), lo[i], inequality=True)
        add(lambda z, t, y: y == i, -hi[i], inequality=True)
        for route, base in enumerate((a, b)):
            add(lambda z, t, y: (z == route)*((t == i) - base[i]))
    add(lambda z, t, y: z == 2, -cap, inequality=True)
    add(lambda z, t, y: t != y, -error, inequality=True)
    if gamma is not None:
        gamma = probability(gamma)
        add(lambda z, t, y: (z == 1) + gamma*(z == 2), -gamma)

    cost = [rational(score(z, t, y)) if y in event else F(0) for z, t, y in index]
    cost += [F(0)]*(1 + slack_count)
    equations = [(row + [F(0)]*(len(cost)-len(row)), rhs) for row, rhs in rows]
    ends = []
    for sign in (-1, 1):
        vertex = maximize([sign*x for x in cost], equations)
        if vertex is None:
            return None
        objective, solution = vertex
        joint = {k: x/solution[off] for k, x in zip(index, solution)}
        ends.append((sign*objective, joint))
    return tuple(ends)
