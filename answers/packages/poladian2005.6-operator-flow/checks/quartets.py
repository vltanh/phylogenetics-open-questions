"""Exact quartet neighbor-joining flow under Poladian's row-and-BLX crossover."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod

EDGES = tuple(combinations(range(4), 2))
SPLITS = ((0, 5), (1, 4), (2, 3))


def mask_probability(mask):
    return Fraction(1, (len(mask) + 1) * comb(len(mask), sum(mask)))


def score_box(parents, mask, split, alpha):
    """Return the left endpoint and positive widths of independent uniforms."""
    left = 0
    widths = []
    for edge in split:
        i, j = EDGES[edge]
        first, second = [matrix[edge] for matrix in parents]
        if mask[i] == mask[j]:
            left += first if mask[i] else second
        else:
            span = abs(first - second)
            left += min(first, second) - alpha * span
            if span:
                widths.append((1 + 2 * alpha) * span)
    return left, tuple(widths)


def terms(box):
    left, widths = box
    for count in range(len(widths) + 1):
        for subset in combinations(widths, count):
            yield left + sum(subset), (-1) ** count


def cdf_at(box, point, inclusive):
    left, widths = box
    if not widths:
        return int(left < point or (inclusive and left == point))
    power = len(widths)
    value = sum(sign * max(point - knot, 0) ** power for knot, sign in terms(box))
    return Fraction(value, factorial(power) * prod(widths))


def truncated_polynomial(box, midpoint, derivative):
    """Polynomial coefficients for the CDF or density on the given open interval."""
    left, widths = box
    if not widths or midpoint < left:
        return [0 if derivative or midpoint < left else 1]
    if midpoint > left + sum(widths):
        return [0 if derivative else 1]
    degree = len(widths) - derivative
    scale = factorial(degree) * prod(widths)
    return [
        sum(
            Fraction(sign * comb(degree, k) * (-knot) ** (degree - k), scale)
            for knot, sign in terms(box) if knot < midpoint
        )
        for k in range(degree + 1)
    ]


def multiply(first, second):
    coefficients = [0] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            coefficients[i + j] += a * b
    return coefficients


def winner_probability(boxes, winner):
    winner_box = boxes[winner]
    others = [(index, box) for index, box in enumerate(boxes) if index != winner]
    point, widths = winner_box
    if not widths:
        return prod(1 - cdf_at(box, point, index < winner) for index, box in others)

    knots = sorted({knot for box in boxes for knot, _ in terms(box)})
    mass = 0
    for low, high in zip(knots, knots[1:]):
        midpoint = Fraction(low + high, 2)
        polynomial = truncated_polynomial(winner_box, midpoint, derivative=True)
        for _, box in others:
            survival = [-coeff for coeff in truncated_polynomial(box, midpoint, derivative=False)]
            survival[0] += 1
            polynomial = multiply(polynomial, survival)
        mass += sum(
            Fraction(coeff * (high ** k - low ** k), k)
            for k, coeff in enumerate(polynomial, 1)
        )
    return mass


def transition(first, second, alpha=Fraction(1)):
    """Probabilities of 12|34, 13|24, and 14|23 for one specified child."""
    if len(first) != 6 or len(second) != 6 or alpha < 0:
        raise ValueError("expected two six-entry quartet matrices and nonnegative alpha")
    parents = tuple(tuple(map(Fraction, matrix)) for matrix in (first, second))
    result = [Fraction(0)] * 3
    for mask in product((False, True), repeat=4):
        boxes = [score_box(parents, mask, split, alpha) for split in SPLITS]
        for winner in range(3):
            result[winner] += mask_probability(mask) * winner_probability(boxes, winner)
    return tuple(result)
