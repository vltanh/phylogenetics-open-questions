"""Exact finite coefficient and row-label inverse on abstract alphabets."""

from fractions import Fraction
from itertools import permutations
from math import prod


def multiply(left, right):
    out = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def powers(linear, maximum):
    result = [[Fraction(1)]]
    for _ in range(maximum):
        result.append(multiply(result[-1], linear))
    return result


def solve(matrix, targets):
    """Exact elimination with one or more simultaneous right-hand sides."""
    size = len(matrix)
    rows = [list(row) + list(targets[i]) for i, row in enumerate(matrix)]
    for column in range(size):
        first = next((i for i in range(column, size) if rows[i][column]), None)
        if first is None:
            raise ValueError("singular coefficient system")
        rows[column], rows[first] = rows[first], rows[column]
        pivot = rows[column][column]
        rows[column] = [x / pivot for x in rows[column]]
        for i in range(size):
            if i != column and rows[i][column]:
                amount = rows[i][column]
                rows[i] = [x - amount * y for x, y in zip(rows[i], rows[column])]
    return tuple(tuple(row[size:]) for row in rows)


def recover_position_rows(beta, c, first_symbol_laws):
    """Rows of the mixed matrix from joint first-symbol probabilities at n=1,...,M."""
    beta, c = Fraction(beta), Fraction(c)
    observed = [tuple(map(Fraction, row)) for row in first_symbol_laws]
    m = len(observed)
    if m == 0 or len(observed[0]) < 2 or any(len(r) != len(observed[0]) for r in observed):
        raise ValueError("expected one complete probability vector for each length 1,...,M")
    q = 1 - beta / (1 + c) if c > 0 else 0
    if not 0 < q < 1:
        raise ValueError("expected a positive-length family process with positive extinction")
    g = 1 - q
    den = powers((1 + c, -c), m)
    num = powers((1 + c - beta, beta - c), m - 1)
    targets = [[value / g for value in multiply(den[m], column)[:m]]
               for column in zip(*observed)]
    columns = [multiply(num[m - 1 - i], den[i]) for i in range(m)]
    rows = solve(tuple(zip(*columns)), tuple(zip(*targets)))
    return tuple(tuple(v / q**i for v in row) for i, row in enumerate(rows))


def recover_equal_input(rows, refresh):
    """Read the positive coordinate difference, with known refresh probabilities."""
    refresh = tuple(map(Fraction, refresh))
    if sum(refresh) != 1 or sum(w > 0 for w in refresh) < 2 or any(w < 0 for w in refresh):
        raise ValueError("expected a refresh law with at least two support symbols")
    word = []
    attenuations = set()
    for row in rows:
        row = tuple(map(Fraction, row))
        if len(row) != len(refresh):
            raise ValueError("row and refresh alphabets differ")
        positive = [i for i, (v, p) in enumerate(zip(row, refresh, strict=True)) if v > p]
        if len(positive) != 1:
            raise ValueError("row has no unique equal-input label")
        i = positive[0]
        rho = (row[i] - refresh[i]) / (1 - refresh[i])
        expected = tuple(rho * (i == j) + (1 - rho) * p for j, p in enumerate(refresh))
        if not 0 < rho < 1 or row != expected:
            raise ValueError("row is outside the equal-input mixture")
        word.append(i)
        attenuations.add(rho)
    if len(attenuations) != 1:
        raise ValueError("rows have inconsistent attenuations")
    return tuple(word), attenuations.pop()


def recover_reversible(rows, alpha):
    """Compare products exactly for small alphabets, then undo the mixture."""
    alpha = Fraction(alpha)
    rows = tuple(tuple(map(Fraction, row)) for row in rows)
    distinct = tuple(dict.fromkeys(rows))
    k = len(distinct)
    if k < 2 or any(len(row) != k for row in distinct) or not 0 < alpha < 1:
        raise ValueError("expected every alphabet symbol and a nontrivial mixture")
    winner, best, tied = None, Fraction(-1), False
    for candidates in permutations(distinct):
        value = prod(row[i] for i, row in enumerate(candidates))
        if value > best:
            winner, best, tied = candidates, value, False
        elif value == best:
            tied = True
    if tied or best <= 0:
        raise ValueError("the row product assignment is not unique and positive")
    labels = {row: i for i, row in enumerate(winner)}
    word = tuple(labels[row] for row in rows)
    stationary_system = [
        [winner[j][i] - (i == j) for j in range(k)] if i < k - 1 else [Fraction(1)] * k
        for i in range(k)
    ]
    equilibrium = tuple(row[0] for row in solve(stationary_system, [(0,)] * (k - 1) + [(1,)]))
    transition = tuple(tuple((value - (1 - alpha) * equilibrium[j]) / alpha
                             for j, value in enumerate(row)) for row in winner)
    return word, equilibrium, transition
