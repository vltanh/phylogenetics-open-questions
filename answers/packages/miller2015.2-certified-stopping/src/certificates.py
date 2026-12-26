"""Exact finite-law certificates for inductive means in CAT(0) spaces.

The generic layer assumes exact metric and geodesic oracles.  It does not implement BHV
geodesics.  Rational stars are supplied as a concrete, independently checkable example.
No floating-point value is accepted as an exact metric value.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from typing import Callable, Generic, Sequence, TypeVar

Point = TypeVar("Point")


def rational(x: int | F) -> F:
    if isinstance(x, bool) or not isinstance(x, (int, F)):
        raise TypeError("An exact int or Fraction is required; floats are not certificates")
    return F(x)


def check_law(weights: Sequence[F]) -> tuple[F, ...]:
    p = tuple(rational(x) for x in weights)
    if not p or any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("A nonempty, normalized nonnegative finite law is required")
    return p


def sparse_transport(p: Sequence[F], q: Sequence[F]) -> tuple[tuple[int, int, F], ...]:
    """Diagonal matching then greedy residual shipping; at most 2m-1 nonzero entries."""
    p, q = check_law(p), check_law(q)
    if len(p) != len(q):
        raise ValueError("The two laws must use the same indexed support")
    diag = [min(a, b) for a, b in zip(p, q)]
    plan = [(i, i, x) for i, x in enumerate(diag) if x]
    supply = [[i, p[i] - diag[i]] for i in range(len(p)) if p[i] > diag[i]]
    demand = [[i, q[i] - diag[i]] for i in range(len(q)) if q[i] > diag[i]]
    i = j = 0
    while i < len(supply) and j < len(demand):
        mass = min(supply[i][1], demand[j][1])
        plan.append((supply[i][0], demand[j][0], mass))
        supply[i][1] -= mass
        demand[j][1] -= mass
        if supply[i][1] == 0:
            i += 1
        if demand[j][1] == 0:
            j += 1
    if i != len(supply) or j != len(demand):
        raise ArithmeticError("Residual mass imbalance")
    check_transport(p, q, plan)
    return tuple(plan)


def check_transport(p: Sequence[F], q: Sequence[F], plan: Sequence[tuple[int, int, F]]) -> None:
    p, q = check_law(p), check_law(q)
    rows, cols = [F(0)] * len(p), [F(0)] * len(q)
    for i, j, mass in plan:
        mass = rational(mass)
        if not 0 <= i < len(p) or not 0 <= j < len(q) or mass < 0:
            raise ValueError("Invalid transport entry")
        rows[i] += mass
        cols[j] += mass
    if tuple(rows) != p or tuple(cols) != q:
        raise ValueError("Transport marginals do not match the target and empirical laws")


def sqrt_enclosure(q: F, digits: int = 30) -> tuple[F, F]:
    q = rational(q)
    if q < 0 or digits < 0:
        raise ValueError("Nonnegative radicand and digit count required")
    num_root, den_root = isqrt(q.numerator), isqrt(q.denominator)
    if num_root*num_root == q.numerator and den_root*den_root == q.denominator:
        exact = F(num_root, den_root)
        return exact, exact
    scale = 10 ** digits
    n = isqrt((q.numerator * scale * scale) // q.denominator)
    lo = F(n, scale)
    hi = lo if lo * lo == q else F(n + 1, scale)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def radius_enclosure(gap: F, transport: F, digits: int = 30) -> tuple[F, F]:
    gap, transport = rational(gap), rational(transport)
    if gap < 0 or transport < 0:
        raise ValueError("Negative certificate input")
    lo, hi = sqrt_enclosure(transport * transport + 2 * gap, digits)
    return (transport + lo) / 2, (transport + hi) / 2


def accepts_tolerance(gap_upper: F, transport_upper: F, tolerance: F) -> bool:
    """Equivalent to the algebraic radius being at most tolerance; no sqrt/rounding."""
    g, w, e = map(rational, (gap_upper, transport_upper, tolerance))
    if g < 0 or w < 0 or e < 0:
        raise ValueError("Nonnegative bounds and tolerance required")
    return w <= e and g <= 2 * e * (e - w)


@dataclass(frozen=True)
class Certificate(Generic[Point]):
    count: int
    center: Point
    frequencies: tuple[F, ...]
    normalized_credit: F
    empirical_risk: F
    gap: F
    transport: F
    coupling: tuple[tuple[int, int, F], ...]

    def radius(self, digits: int = 30) -> tuple[F, F]:
        return radius_enclosure(self.gap, self.transport, digits)

    def accepts(self, tolerance: F) -> bool:
        return accepts_tolerance(self.gap, self.transport, tolerance)


class SturmAccumulator(Generic[Point]):
    """A pathwise observer: randomization and all stopping choices are left to the caller."""
    def __init__(self, points: Sequence[Point], weights: Sequence[F], first: int,
                 distance: Callable[[Point, Point], F],
                 interpolate: Callable[[Point, Point, F], Point]):
        self.points = tuple(points)
        self.weights = check_law(weights)
        if len(self.points) != len(self.weights) or not 0 <= first < len(self.points):
            raise ValueError("Support/index mismatch")
        self.distance, self.interpolate = distance, interpolate
        self.center = self.points[first]
        self.n = 1
        self.counts = [0] * len(self.points)
        self.counts[first] = 1
        self.credit_sum = F(0)

    def update(self, index: int) -> None:
        if not 0 <= index < len(self.points):
            raise ValueError("Sample index outside support")
        point = self.points[index]
        d = rational(self.distance(self.center, point))
        if d < 0:
            raise ValueError("Negative metric value")
        t = F(1, self.n + 1)
        self.credit_sum += (1 - t) * d * d
        self.center = self.interpolate(self.center, point, t)
        self.n += 1
        self.counts[index] += 1

    def certify(self) -> Certificate[Point]:
        q = tuple(F(k, self.n) for k in self.counts)
        ds = tuple(rational(self.distance(self.center, x)) for x in self.points)
        if any(d < 0 for d in ds):
            raise ValueError("Negative metric value")
        f = sum((a * d * d for a, d in zip(q, ds)), F(0))
        credit = self.credit_sum / self.n
        gap = f - credit
        if gap < 0:
            raise ValueError("Negative gap: the supplied oracles/history are inconsistent")
        plan = sparse_transport(self.weights, q)
        cost = F(0)
        for i, j, mass in plan:
            if i != j:
                d = rational(self.distance(self.points[i], self.points[j]))
                if d < 0:
                    raise ValueError("Negative metric value")
                cost += mass * d
        return Certificate(self.n, self.center, q, credit, f, gap, cost, plan)


StarPoint = tuple[int, F]


def star_point(page: int, radius: F) -> StarPoint:
    radius = rational(radius)
    if not isinstance(page, int) or page < 0 or radius < 0:
        raise ValueError("A nonnegative page and radius are required")
    return (page if radius else 0, radius)


def star_distance(x: StarPoint, y: StarPoint) -> F:
    return abs(x[1] - y[1]) if x[0] == y[0] else x[1] + y[1]


def star_interpolate(x: StarPoint, y: StarPoint, t: F) -> StarPoint:
    t = rational(t)
    if not 0 <= t <= 1:
        raise ValueError("Interpolation fraction outside [0,1]")
    if x[0] == y[0]:
        return star_point(x[0], (1 - t) * x[1] + t * y[1])
    signed = (1 - t) * x[1] - t * y[1]
    return star_point(x[0], signed) if signed >= 0 else star_point(y[0], -signed)


if __name__ == "__main__":
    points = [star_point(0, F(1)), star_point(1, F(1)),
              star_point(2, F(4)), star_point(0, F(0))]
    acc = SturmAccumulator(points, [F(1,3), F(1,3), F(1,6), F(1,6)],
                           0, star_distance, star_interpolate)
    acc.update(1)
    acc.update(2)
    cert = acc.certify()
    print("Sharp three-sample example")
    print("center:", cert.center, "credit:", cert.normalized_credit)
    print("gap:", cert.gap, "transport:", cert.transport)
    print("rigorous radius interval:", cert.radius())
    print("accepts 4/3:", cert.accepts(F(4,3)), "accepts 1:", cert.accepts(F(1)))
