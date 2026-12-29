"""Length-specific inversion exposure from synthetic circular signed orders."""
from cmath import exp
from math import cos, log, pi


def reverse_complement(word):
    return tuple(-item for item in reversed(word))


def invert(word, start, length):
    n = len(word)
    target = list(word)
    for j in range(length):
        target[(start + j) % n] = -word[(start + length - 1 - j) % n]
    return tuple(target)


def frequencies(n, max_length):
    if max_length < 1 or n < 2 * max_length:
        raise ValueError("use at least twice as many markers as the largest inversion")
    if max_length == 1:
        return [0]
    return [j * n // (2 * (max_length - 1)) for j in range(max_length)]


def design(n, max_length):
    return [
        [length + sum(cos(theta * (length - 1 - 2 * j)) for j in range(length))
         for length in range(1, max_length + 1)]
        for k in frequencies(n, max_length)
        for theta in [2 * pi * k / n]
    ]


def _index(word):
    entries = {abs(item): (i, 1 if item > 0 else -1) for i, item in enumerate(word)}
    if not word or 0 in entries or len(entries) != len(word):
        raise ValueError("use distinct nonzero signed markers")
    return entries


def concordances(first, second, ks, align=True):
    n = len(first)
    left = _index(first)
    right = _index(second)
    if right.keys() != left.keys():
        raise ValueError("the two orders must use the same markers")
    sign_sum = sum(s * right[item][1] for item, (_, s) in left.items())
    anchor = min(left)
    if align and (sign_sum < 0 or (sign_sum == 0 and left[anchor][1] != right[anchor][1])):
        right = _index(reverse_complement(second))
    increments = [(right[item][0] - i, s * right[item][1]) for item, (i, s) in left.items()]
    return [
        sum(s * exp(2j * pi * ((k * offset) % n) / n) for offset, s in increments) / n
        for k in ks
    ]


def solve(matrix, values):
    rows = [list(row) + [y] for row, y in zip(matrix, values)]
    for col in range(len(rows)):
        pivot = max(range(col, len(rows)), key=lambda r: abs(rows[r][col]))
        if abs(rows[pivot][col]) < 1e-13:
            raise ArithmeticError("frequency inversion is numerically ill-conditioned")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        denominator = rows[col][col]
        rows[col] = [entry / denominator for entry in rows[col]]
        for r in range(len(rows)):
            if r != col:
                factor = rows[r][col]
                rows[r] = [x - factor * y for x, y in zip(rows[r], rows[col])]
    return [row[-1] for row in rows]


def estimate(first, second, max_length, floor=1e-12):
    """Estimate expected events of each length per start position."""
    if not 0 < floor < 1:
        raise ValueError("the log floor must lie between zero and one")
    moments = concordances(first, second, frequencies(len(first), max_length))
    values = [-log(max(floor, min(1, abs(moment)))) for moment in moments]
    estimates = solve(design(len(first), max_length), values)
    return tuple(max(0, value) for value in estimates)
