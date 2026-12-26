"""Exact root-block inversion for finite-support cross-root length fixtures."""
from fractions import Fraction
from itertools import combinations


def row(kernel, degree, z, derivative=False):
    return sum(
        mass * (i * z ** (i - 1) if derivative else z ** i)
        for (i, j), mass in kernel.items() if j == degree and (i > 0 or not derivative)
    )


def cross_coefficient(kernel, degree, z, derivative=False):
    """Calculate the leading mixed coefficient or its derivative at z = 1."""
    zero = kernel[0, 0]
    numerator = zero * row(kernel, degree, z, derivative)
    numerator -= kernel.get((0, degree), 0) * row(kernel, 0, z, derivative)
    return numerator / (zero * row(kernel, 0, z))


def extract_ancestral(kernel):
    """Input is one-cycle length law at the two leaves, after the known count inversion."""
    transposed = {(j, i): mass for (i, j), mass in kernel.items()}
    f = Fraction
    degrees = sorted({j for _, j in kernel if j > 0})
    m = next(j for j in degrees if cross_coefficient(kernel, j, f(1, 2)) != 0)
    r = cross_coefficient(kernel, m, f(1), True) / cross_coefficient(transposed, m, f(1), True)

    def transformed(z):
        forward = cross_coefficient(kernel, m, z)
        reverse = cross_coefficient(transposed, m, z)
        return (forward / reverse - 1) / (r - 1)

    def components(z):
        value = transformed(z)
        return z**m - value, z**m * (1 - value), cross_coefficient(kernel, m, z)

    # Any two evaluation points with independent rows give the same result.
    samples = [components(f(j, 13)) for j in range(1, 13)]
    for (a, b, u), (c, d, v) in combinations(samples, 2):
        if a * d != b * c:
            x = (a * v - c * u) / (u * d - b * v)
            y = r * (1 + x) - 1
            break
    else:
        raise ValueError("fixture grid has no independent evaluation pair")

    def deletion(z):
        value = transformed(z)
        return value / (1 + x * (1 - value))

    return x / (1 + x), y / (1 + y), deletion
