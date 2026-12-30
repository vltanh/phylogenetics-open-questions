"""Exact arithmetic on abstract stationary binary-output Markov models."""
from fractions import Fraction
from itertools import groupby, product
from math import isqrt, prod


def star(entry, exit, mixture):
    """Center with two equal-exit satellite states and no direct switch between them."""
    a, b, w = map(Fraction, (entry, exit, mixture))
    if not all(0 < x < 1 for x in (a, b, w)):
        raise ValueError("Entry, exit and mixing probabilities must be in the interior.")
    transition = ((1-a, a*w, a*(1-w)), (b, 1-b, 0), (b, 0, 1-b))
    initial = (b/(a+b), a*w/(a+b), a*(1-w)/(a+b))
    return initial, transition


def row_matrix(row, matrix):
    return tuple(sum(w * v for w, v in zip(row, col, strict=True)) for col in zip(*matrix, strict=True))


def mm(a, b):
    return tuple(row_matrix(row, b) for row in a)


def likelihood(initial, transition, means, word, grouped=False):
    """Likelihood of a synthetic binary word with optional exact run grouping."""
    means = tuple(map(Fraction, means))
    operators = [
        tuple(tuple(p * (mu if symbol else 1-mu) for p in row)
              for mu, row in zip(means, transition, strict=True))
        for symbol in (0, 1)
    ]
    row = initial
    if not grouped:
        for symbol in word:
            row = row_matrix(row, operators[symbol])
        return sum(row)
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
            rows[i] = [a - factor*b for a, b in zip(rows[i], rows[r], strict=True)]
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


def centered_table(table):
    """Short lag moments of an exact law on four or five bits."""
    n = len(next(iter(table)))
    if n not in (4, 5) or set(table) != set(product((0, 1), repeat=n)):
        raise ValueError("Supply a complete table of four or five bits.")
    if sum(table.values()) != 1 or min(table.values()) < 0:
        raise ValueError("Expected probabilities summing to one.")
    mean = sum(Fraction(p) * word[0] for word, p in table.items())

    def centered(*indices):
        return sum(Fraction(p) * prod(word[j] - mean for j in indices)
                   for word, p in table.items())

    return mean, centered


def flat_modes(c1, c2, t11, quad):
    """Recover the transition from a vanishing center contrast."""
    beta = c2 / c1
    within = c1 / beta
    psi = t11 / (within * beta**2)
    ratio = (quad/beta**2 - within**2 - within*psi**2*beta) / within**2
    alpha = beta * ratio / (ratio + 1 - beta)
    return alpha, beta, within


def recover_star(five_law, known_center=None):
    """Invert an exact rational word table within the stated identifiability regimes.

    The unanchored input uses five bits and requires a nonsingular fork.
    At a known center distinct from both satellites, four bits suffice.
    The inverse checks every supplied probability against its reconstruction.
    """
    table = five_law
    mean, centered = centered_table(table)
    n = len(next(iter(table)))
    c1, c2, c3 = (centered(0, k) for k in (1, 2, 3))
    t11, t12 = centered(0, 1, 2), centered(0, 1, 3)
    quad = centered(0, 1, 2, 3)
    if known_center is None:
        if n != 5:
            raise ValueError("Unanchored recovery requires five symbols.")
        four = {w: table[w+(0,)] + table[w+(1,)] for w in product((0, 1), repeat=4)}
        if rank(block_matrix(four)) != 3:
            raise ValueError("The law has no separated fork representation.")
    else:
        known_center = Fraction(known_center)

    try:
        if (known_center is None and c1*c3 == c2*c2) or known_center == mean:
            alpha, beta, within = flat_modes(c1, c2, t11, quad)
            shift = Fraction(0)
        elif known_center is None:
            c4, t22 = centered(0, 4), centered(0, 2, 4)
            total, determinant = solve2(c2, -c1, c3, -c2, c3, c4)
            alpha, beta = roots(total, determinant)
            _, within = solve2(alpha, beta, alpha**2, beta**2, c1, c2)
            shift = -(t22-total*t12+determinant*t11) / (
                within * determinant * (alpha-beta)**2)
        else:
            offset = known_center - mean
            pivot = offset*t11 - offset**2*c2 + c1**2
            if not pivot:
                raise ValueError("The known center must differ from the satellite means.")
            beta = (offset*t12 - offset**2*c3 + c1*c2) / pivot
            alpha = (beta*c1 - c2) / ((1-beta)*offset**2)
            r = (1-beta)/(1-alpha)
            shift = -r*offset/(1-r)
            within = (c1 - alpha*r*offset**2/(1-r)) / beta

        a, b = beta - alpha, 1 - beta
        r = b / (a+b)
        sigma = 1-r
        contrast = -shift/r
        between = r*sigma*contrast**2
        phi = (sigma-r)*contrast
        psi = (t11 - between*phi*alpha**2 - 2*within*shift*alpha*beta) / (within*beta**2)
        lo, hi = roots(psi-shift, -within/sigma)
        w = hi/(hi-lo)
    except ZeroDivisionError as exc:
        raise ValueError("Degenerate moment system.") from exc

    satellite = mean + shift
    means = satellite + contrast, satellite + lo, satellite + hi
    if not all(0 <= p <= 1 for p in means) or means[1] >= means[2]:
        raise ValueError("Invalid emission parameters.")
    if known_center is not None and known_center != means[0]:
        raise ValueError("Inconsistent center.")
    if law(*star(a, b, w), means, n) != table:
        raise ValueError("The proposed fork fails the full word table.")
    return (a, b, w), means


def tagged(a, b, q, u, v, means):
    """Stationary row, transition and emissions for the origin-tagged chain."""
    weights = (q*u, q*(1-u), (1-q)*v, (1-q)*(1-v))
    initial = (b/(a+b),) + tuple(a*w/(a+b) for w in weights)
    first = (1-a,) + tuple(a*w for w in weights)
    rest = tuple((b,) + tuple((1-b) if i == j else 0 for j in range(4))
                 for i in range(4))
    return initial, (first,)+rest, tuple(means[i] for i in (0, 1, 2, 1, 2))


def feasible_interval(weight, within, outside):
    """Sharp fraction interval for separated closed calibration bands."""
    l, u = within
    j, v = outside
    if not 0 <= j <= v < l <= u <= 1:
        raise ValueError("Expected separated calibration bands.")
    return max(0, (weight-v)/(u-v)), min(1, (weight-j)/(l-j))
