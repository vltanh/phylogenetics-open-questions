"""Finite coefficient inversion for the critical binary-word calculation."""

from fractions import Fraction


def multiply(left, right):
    out = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def powers(linear, maximum):
    values = [[Fraction(1)]]
    for _ in range(maximum):
        values.append(multiply(values[-1], linear))
    return values


def solve(columns, values):
    """Exact elimination for the square polynomial change of basis."""
    rows = [list(row) + [value] for row, value in zip(zip(*columns), values)]
    size = len(rows)
    for column in range(size):
        first = next(i for i in range(column, size) if rows[i][column])
        rows[column], rows[first] = rows[first], rows[column]
        pivot = rows[column][column]
        rows[column] = [x / pivot for x in rows[column]]
        for i in range(size):
            if i != column and rows[i][column]:
                amount = rows[i][column]
                rows[i] = [x - amount * y for x, y in zip(rows[i], rows[column])]
    return [row[-1] for row in rows]


def recover_word(depth, attenuation, refresh, coefficients):
    """Use f_n = P(L=n, first=1) - refresh*P(L=n), for n=1,...,M."""
    h, u, p = map(Fraction, (depth, attenuation, refresh))
    coefficients = list(map(Fraction, coefficients))
    length = len(coefficients)
    if h <= 0 or u <= 0 or p < 0 or p > 1 or not length:
        raise ValueError("expected positive depth, attenuation and root length, and a valid refresh probability")
    q = h / (1 + h)
    d_powers = powers((1 + h, -h), length)
    n_powers = powers((h, 1 - h), length - 1)
    target = [x / u for x in multiply(d_powers[-1], coefficients)[:length]]
    columns = [multiply(n_powers[length - i - 1], d_powers[i]) for i in range(length)]
    bits = [p + coefficient / q**i
            for i, coefficient in enumerate(solve(columns, target))]
    if any(bit not in (0, 1) for bit in bits):
        raise ValueError("the supplied population coefficients do not give a binary word")
    return tuple(map(int, bits))
