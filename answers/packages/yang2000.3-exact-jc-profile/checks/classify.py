"""Exact clock-triple profile classification for integer site counts."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import pairwise
from json import dumps
from math import prod

import sympy as sp
from z3 import RealVal
from z3.z3num import Numeral, RealVarVector, isolate_roots


X, Y = sp.symbols("x y")
ZX, ZY = RealVarVector(2)
LABELS = ("12", "23", "31")


def pattern_weights(x, y):
    """64 times the probability of one particular pattern of each type."""
    u, v = x * x, x * y
    w = u * y
    return (
        1 + 3 * u + 6 * v + 6 * w,
        1 + 3 * u - 2 * v - 2 * w,
        1 - u + 2 * v - 2 * w,
        1 - u - 2 * v + 2 * w,
    )


def zpoly(poly, *variables):
    """Transfer an expanded rational polynomial without decimal floats."""
    return sum(
        (RealVal(str(coefficient)) * prod(v ** p for v, p in zip(variables, powers) if p)
         for powers, coefficient in poly.terms() if coefficient),
        RealVal(0),
    )


def roots_in_unit_interval(poly):
    if poly.degree() <= 0:
        return []
    return sorted(root for root in isolate_roots(zpoly(poly.sqf_part(), ZX)) if 0 < root < 1)


def interval_sample(left, right):
    """Find a rational strictly between two distinct real algebraic numbers."""
    precision = 6
    while left.upper(precision) >= right.lower(precision):
        precision *= 2
    return (left.upper(precision) + right.lower(precision)) / 2


def score_numerators(counts):
    active = [(f, p) for f, p in zip(counts, pattern_weights(X, Y)) if f]
    return tuple(
        sp.Poly(sum(
            f * sp.diff(p, direction) * prod(
                other for j, (_, other) in enumerate(active) if i != j
            )
            for i, (f, p) in enumerate(active)
        ), X, Y, domain=sp.QQ)
        for direction in (X, Y)
    )


def restrict_x(poly, field, x):
    coefficients = {}
    for (i, j), c in poly.terms():
        coefficients[j] = coefficients.get(j, field.zero) + field.convert(c) * x**i
    return sp.Poly.from_dict(coefficients, Y, domain=field)


def candidate_at_rational(gx, gy, x):
    value = sp.QQ.convert(x.as_fraction())
    common = sp.gcd(restrict_x(gx, sp.QQ, value), restrict_x(gy, sp.QQ, value))
    if common.degree() <= 0:
        return []
    return [(x, y) for y in isolate_roots(zpoly(common, ZX)) if 0 < y < x]


def polynomial_interval(coefficients, x, precision):
    xlo, xhi = coordinate_interval(x, precision)
    low, high = Fraction(0), Fraction(0)
    for c in coefficients:
        products = (low * xlo, low * xhi, high * xlo, high * xhi)
        low, high = min(products) + c, max(products) + c
    return low, high


def linear_fiber_roots(lift, factor, roots):
    """Lift a monic y + a(x) via a univariate polynomial and rational bounds."""
    elimination = sp.Poly(sp.resultant(factor.as_expr(), lift.as_expr(), X), Y, domain=sp.QQ)
    ys = isolate_roots(zpoly(elimination.sqf_part(), ZX))
    offset = sp.Poly(-lift.as_expr().subs(Y, 0), X, domain=sp.QQ)
    coefficients = [Fraction(str(c)) for c in offset.all_coeffs()]
    for x in roots:
        options = ys
        precision = 6
        while len(options) > 1:
            low, high = polynomial_interval(coefficients, x, precision)
            options = [y for y in options
                       if y.lower(precision).as_fraction() <= high
                       and low <= y.upper(precision).as_fraction()]
            precision *= 2
        y, = options
        if 0 < y < x:
            yield x, y


def lift_algebraic_fibers(gx, gy, factor, roots):
    field = sp.QQ.algebraic_field(sp.CRootOf(factor.as_expr(), 0))
    common = sp.gcd(restrict_x(gx, field, field.unit), restrict_x(gy, field, field.unit))
    if common.degree() <= 0:
        return []
    lift = sp.Poly.from_dict({
        (len(coefficients) - i - 1, j): sp.QQ.convert(coefficient)
        for (j,), value in common.rep.to_dict().items()
        for coefficients in [value.to_list()]
        for i, coefficient in enumerate(coefficients)
    }, X, Y, domain=sp.QQ)
    if common.degree() == 1:
        return list(linear_fiber_roots(lift, factor, roots))
    relation = zpoly(lift, ZX, ZY)
    return [(x, y) for x in roots for y in isolate_roots(relation, [x]) if 0 < y < x]


def critical_slices(gx, gy):
    if gx.is_zero:
        projection = sp.Poly(1, X, domain=sp.QQ)
    else:
        common = sp.gcd(gx, gy)
        elimination = sp.resultant(gx.exquo(common).as_expr(),
                                  gy.exquo(common).as_expr(), Y)
        projection = sp.Poly(elimination, X, domain=sp.QQ)
        if projection.is_zero:
            raise ArithmeticError("The coprime score numerators gave a zero resultant.")
    for side in (0, X):
        edge = sp.Poly(gy.as_expr().subs(Y, side), X, domain=sp.QQ)
        if edge.is_zero:
            # A zero score on a whole edge excludes a root strictly inside its fiber.
            return []
        projection *= edge
    cuts = []
    candidates = []
    for factor, _ in projection.factor_list()[1]:
        roots = roots_in_unit_interval(factor)
        if not roots:
            continue
        cuts.extend(roots)
        if factor.degree() == 1:
            candidates.extend(candidate_at_rational(gx, gy, roots[0]))
        else:
            candidates.extend(lift_algebraic_fibers(gx, gy, factor, roots))
    boundaries = [Numeral(0), *sorted(cuts), Numeral(1)]
    for left, right in pairwise(boundaries):
        candidates.extend(candidate_at_rational(gx, gy, interval_sample(left, right)))
    return candidates


def split_interior(counts):
    return critical_slices(*score_numerators(counts))


def star_points(counts):
    constant, same, other, distinct = counts
    pair = same + other
    a, p, q = 1 + 9 * X**2 + 6 * X**3, 1 + X + 2 * X**2, 1 + 2 * X
    h = sp.Poly(
        9 * constant * (1 - X**2) * p * q
        + pair * (1 - 3 * X) * a * q
        - 3 * distinct * a * p,
        X, domain=sp.QQ,
    )
    return [(s, s) for s in (Numeral(0), *roots_in_unit_interval(h), Numeral(1))]


def resolved_edges(counts):
    constant, same, other, distinct = counts
    total = sum(counts)
    x_squared = max(Fraction(0), Fraction(4 * (constant + same) - total, 3 * total))
    if x_squared:
        yield Numeral(str(x_squared)).root(2), Numeral(0)
    if not (other or distinct):
        y = max(Fraction(0), Fraction(3 * constant - same, 3 * total))
        if y < 1:
            yield Numeral(1), Numeral(str(y))


def coordinate_interval(value, precision):
    return (max(Fraction(0), value.lower(precision).as_fraction()),
            min(Fraction(1), value.upper(precision).as_fraction()))


def likelihood_interval(point, counts, precision):
    (xl, xh), (yl, yh) = (coordinate_interval(v, precision) for v in point)
    u, v, w = (xl**2, xh**2), (xl * yl, xh * yh), (xl**2 * yl, xh**2 * yh)
    coefficients = ((3, 6, 6), (3, -2, -2), (-1, 2, -2), (-1, -2, 2))
    bounds = [(Fraction(1), Fraction(1))]
    for weight, row in zip(counts, coefficients):
        if weight:
            intervals = [sorted((c * a, c * b)) for c, (a, b) in zip(row, (u, v, w))]
            lo = max(Fraction(0), 1 + sum(a for a, _ in intervals))
            hi = 1 + sum(b for _, b in intervals)
            bounds.append((lo**weight, hi**weight))
    return tuple(prod(side) for side in zip(*bounds))


def compare(left, right, counts):
    """Compare strictly by rational enclosures, resolving overlap algebraically."""
    if left == right:
        return 0
    for precision in (6, 14, 28):
        ll, lu = likelihood_interval(left, counts, precision)
        rl, ru = likelihood_interval(right, counts, precision)
        if ll > ru:
            return 1
        if rl > lu:
            return -1
        if ll == lu == rl == ru:
            return 0
    left_value, right_value = (
        prod((p**n for n, p in zip(counts, pattern_weights(*point)) if n), start=Numeral(1))
        for point in (left, right)
    )
    if left_value == right_value:
        return 0
    return 1 if left_value > right_value else -1


def maxima(points, counts):
    best = []
    for point in points:
        cmp = compare(point, best[0], counts) if best else 1
        if cmp > 0:
            best = [point]
        elif cmp == 0:
            best.append(point)
    return best


def classify(site_counts):
    if len(site_counts) != 5 or any(not isinstance(n, int) or n < 0 for n in site_counts) or not sum(site_counts):
        raise ValueError("Provide five nonnegative integer counts with positive sum.")
    constant, a, b, c, distinct = site_counts
    largest = max(a, b, c)
    counts = constant, largest, a + b + c - largest, distinct
    stars = maxima(star_points(counts), counts)
    binary_points = [*resolved_edges(counts), *split_interior(counts)]
    winners = maxima([*stars, *binary_points], counts)
    best_star = any(x == y for x, y in winners)
    best_resolved = any(y < x for x, y in winners)
    finite_resolved = any(0 < y < x for x, y in winners)
    star_finite_at_own_optimum = any(y > 0 for _, y in stars)
    finite_star = best_star and star_finite_at_own_optimum
    cherries = [label for label, count in zip(LABELS, (a, b, c)) if count == largest]
    return {
        "star_is_optimal": best_star,
        "finite_star_is_optimal": finite_star,
        "finite_star_attains_its_own_supremum": star_finite_at_own_optimum,
        "resolved_strictly_beats_star_supremum": not best_star,
        "resolved_optimal_cherries": cherries if best_resolved else [],
        "finite_resolved_optimal_cherries": cherries if finite_resolved else [],
        "finite_global_optimum": finite_star or finite_resolved,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs=5, type=int,
                        help="n_same n_cherry12 n_cherry23 n_cherry31 n_distinct")
    print(dumps(classify(parser.parse_args().counts), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
