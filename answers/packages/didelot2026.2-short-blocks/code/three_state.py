"""Exact arithmetic on abstract stationary binary-output Markov models."""
from fractions import Fraction
from itertools import product
from math import isqrt


def star(entry, exit, mixture):
    """Center with two equal-exit satellite states and no direct switch between them."""
    a, b, w = map(Fraction, (entry, exit, mixture))
    if not all(0 < x < 1 for x in (a, b, w)):
        raise ValueError("Entry, exit and mixing probabilities must be in the interior.")
    transition = ((1-a, a*w, a*(1-w)), (b, 1-b, 0), (b, 0, 1-b))
    initial = (b/(a+b), a*w/(a+b), a*(1-w)/(a+b))
    return initial, transition


def row_matrix(row, matrix):
    return tuple(sum(w * v for w, v in zip(row, col)) for col in zip(*matrix))


def mm(a, b):
    return tuple(row_matrix(row, b) for row in a)


def likelihood(initial, transition, means, word, grouped=False):
    """Likelihood of a synthetic binary word with optional exact run grouping."""
    means = tuple(map(Fraction, means))
    operators = [
        tuple(tuple(p * (mu if symbol else 1-mu) for p in row)
              for mu, row in zip(means, transition))
        for symbol in (0, 1)
    ]
    row = initial
    if not grouped:
        for symbol in word:
            row = row_matrix(row, operators[symbol])
        return sum(row)
    from itertools import groupby
    powers = [[op] for op in operators]
    for symbol, run in groupby(word):
        count = sum(1 for _ in run)
        bit = 0
        while count:
            if bit >= len(powers[symbol]):
                last = powers[symbol][-1]
                powers[symbol].append(mm(last, last))
            if count & 1:
                row = row_matrix(row, powers[symbol][bit])
            count >>= 1
            bit += 1
    return sum(row)


def law(initial, transition, means, length):
    return {
        word: likelihood(initial, transition, means, word)
        for word in product((0, 1), repeat=length)
    }


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    r = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r+1, len(rows)):
            factor = rows[i][col] / rows[r][col]
            rows[i] = [a - factor*b for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            return r
    return r


def block_matrix(four_law):
    words = tuple(product((0, 1), repeat=2))
    return tuple(tuple(four_law[a+b] for b in words) for a in words)


def moments(five_law):
    mean = sum(p * bit[0] for bit, p in five_law.items())
    covs = [
        sum(p * (bits[0] - mean) * (bits[j] - mean) for bits, p in five_law.items())
        for j in range(1, 5)
    ]
    triple = sum(
        p * (bits[0] - mean) * (bits[1] - mean) * (bits[2] - mean)
        for bits, p in five_law.items()
    )
    return mean, covs, triple


def solve2(a, b, c, d, e, f):
    determinant = a * d - b * c
    if not determinant:
        raise ValueError("A two-mode moment system is degenerate.")
    return (e*d - b*f) / determinant, (a*f - e*c) / determinant


def square_root(value):
    value = Fraction(value)
    if value < 0:
        raise ValueError("Expected a nonnegative discriminant.")
    p, q = isqrt(value.numerator), isqrt(value.denominator)
    if p*p != value.numerator or q*q != value.denominator:
        raise ValueError("This exact rational reference requires a rational square root.")
    return Fraction(p, q)


def roots(total, prod):
    delta = square_root(total**2 - 4*prod)
    return (total - delta)/2, (total + delta)/2


def recover_star(five_law, known_center=None):
    """Recover the abstract star parameters, assuming both covariance modes are present.

    With no known center mean, the center mean must lie below the imported mean.
    The function serves as an exact rational synthetic verifier.
    """
    mean, (c1, c2, c3, c4), triple = moments(five_law)
    total, prod = solve2(c2, -c1, c3, -c2, c3, c4)
    alpha, beta = roots(total, prod)
    a, b = beta - alpha, 1 - beta
    between, within = solve2(alpha, beta, alpha**2, beta**2, c1, c2)
    pi0 = b / (a+b)
    mu0 = Fraction(known_center) if known_center is not None else (
        mean - (1-pi0) * square_root(between / (pi0*(1-pi0)))
    )
    imported_mean = (mean - pi0*mu0) / (1-pi0)
    variance = within / (1-pi0)
    shift = imported_mean - mean
    third = (
        (triple - pi0*alpha**2*(mu0-mean)**3) / (1-pi0)
        - alpha**2*shift**3 - shift*(2*alpha*beta+beta**2)*variance
    ) / beta**2
    lo, hi = roots(third / variance, -variance)
    w = hi / (hi-lo)
    return (a, b, w), (mu0, imported_mean + lo, imported_mean + hi)
