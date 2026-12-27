"""Rational inverse on finite-support one-block PGFs used in the checks."""
from fractions import Fraction
from itertools import combinations


def polynomial_row(kernel, degree, z, derivative=False):
    return sum(
        weight * (i * z ** (i - 1) if derivative else z ** i)
        for (i, j), weight in kernel.items() if j == degree and (i > 0 or not derivative)
    )


def mixed_coefficient(kernel, degree, z, derivative=False):
    """First nonzero order of R - 1. A derivative is evaluated only at z = 1."""
    zero = kernel[0, 0]
    boundary = kernel.get((0, degree), 0)
    numerator = zero * polynomial_row(kernel, degree, z, derivative)
    numerator -= boundary * polynomial_row(kernel, 0, z, derivative)
    return numerator / (zero * polynomial_row(kernel, 0, z))


def recover(kernel):
    """Recover survival and length PGFs from K in the unequal-branch nongeometric case."""
    transposed = {(j, i): weight for (i, j), weight in kernel.items()}
    f = Fraction
    degrees = sorted({j for _, j in kernel if j > 0})
    m = next(j for j in degrees if mixed_coefficient(kernel, j, f(1, 2)) != 0)
    r = mixed_coefficient(kernel, m, f(1), True) / mixed_coefficient(transposed, m, f(1), True)

    def ratio(z):
        return (mixed_coefficient(kernel, m, z) / mixed_coefficient(transposed, m, z) - 1) / (r - 1)

    def components(z):
        value = ratio(z)
        return z**m - value, z**m * (1 - value), mixed_coefficient(kernel, m, z)

    # Nongeometric finite-support examples need only a few trials. Extend the
    # exact rational grid until it finds two independent rows.
    for denominator in range(3, 100):
        rows = [components(f(numerator, denominator)) for numerator in range(1, denominator)]
        for (a, b, u), (c, d, v) in combinations(rows, 2):
            determinant = a * d - b * c
            if determinant:
                x = (a * v - c * u) / (u * d - b * v)
                y = r * (1 + x) - 1
                break
        else:
            continue
        break
    else:
        raise ValueError("no independent rows on the checked rational grid")

    p1, p2 = x / (1 + x), y / (1 + y)
    u1 = 1 - sum(v for (i, _), v in kernel.items() if i == 0) / (1 - p1)
    u2 = 1 - sum(v for (_, j), v in kernel.items() if j == 0) / (1 - p2)

    def deletion(z):
        value = ratio(z)
        return value / (1 + x * (1 - value))

    def insertion(z):
        marginal = sum(value * z**i for (i, _), value in kernel.items())
        return (marginal / (1 - p1 + p1 * deletion(z)) - (1 - u1)) / u1

    return (p1, p2), (u1, u2), deletion, insertion
