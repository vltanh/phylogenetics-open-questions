"""Exact signed squared-distance minimization on a finite metric star.

Input coordinates and weights are fractions. The returned set is represented
without identifying a ray label with the common origin.
"""
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable


@dataclass(frozen=True)
class Result:
    kind: str
    minimum: Fraction | None
    points: tuple[tuple[int, Fraction], ...] = ()
    zero_rays: tuple[int, ...] = ()
    origin: bool = False


def solve(ray_count: int, data: Iterable[tuple[Fraction, int, Fraction]]) -> Result:
    """Return all minimizers in O(number of observations + number of rays).

    kind='unbounded' means there is no finite lower bound; 'flat' additionally
    lists rays on which every nonnegative radius is minimizing. For positive
    mass, points lists all nonzero minimizers, and origin records the origin.
    Arithmetic complexity treats each exact rational operation as one step.
    """
    if ray_count < 1:
        raise ValueError('A star must have at least one ray.')
    signed_first = [Fraction(0) for _ in range(ray_count)]
    total = Fraction(0)
    first = Fraction(0)
    constant = Fraction(0)
    for w, ray, radius in data:
        if not 0 <= ray < ray_count or radius < 0:
            raise ValueError('Invalid ray or negative radius.')
        w, radius = Fraction(w), Fraction(radius)
        total += w
        first += w * radius
        signed_first[ray] += w * radius
        constant += w * radius * radius
    moments = [2 * x - first for x in signed_first]
    if total < 0 or (total == 0 and max(moments) > 0):
        return Result('unbounded', None)
    if total == 0:
        return Result('flat', constant, zero_rays=tuple(
            j for j, b in enumerate(moments) if b == 0), origin=True)
    maximum = max(Fraction(0), max(moments))
    minimum = constant - maximum * maximum / total
    if maximum == 0:
        return Result('finite', minimum, origin=True)
    return Result('finite', minimum, points=tuple(
        (j, maximum / total) for j, b in enumerate(moments) if b == maximum))


def distance(x: tuple[int, Fraction], y: tuple[int, Fraction]) -> Fraction:
    return abs(x[1] - y[1]) if x[0] == y[0] else x[1] + y[1]


def objective(data, x):
    return sum((w * distance(x, (j, r)) ** 2 for w, j, r in data), Fraction(0))
