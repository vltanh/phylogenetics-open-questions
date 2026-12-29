"""Likelihood and confidence limits for dated fossil survey summaries."""
from dataclasses import dataclass
from fractions import Fraction
from math import exp, expm1, inf, log


@dataclass(frozen=True)
class Survey:
    relative: float
    start: float
    rate: float
    interval: tuple[float, float] | None

    def timing(self, scale):
        return scale * self.relative

    def score(self, scale, *, conditional=False):
        t = self.timing(scale)
        if self.interval is None:
            assert not conditional
            return -self.rate * max(t - self.start, 0)
        low, high = self.interval
        if t <= low:
            return -inf
        score = log(-expm1(-self.rate * (min(t, high) - low)))
        score -= self.rate * max(t - high, 0)
        if conditional:
            score -= log(-expm1(-self.rate * (t - self.start)))
        return score

    def derivative(self, scale, *, left=False, conditional=False):
        t = self.timing(scale)
        slope = self.rate * self.relative
        if self.interval is None:
            assert not conditional
            return 0 if t < self.start or (left and t == self.start) else -slope
        low, high = self.interval
        if t <= low:
            return inf
        result = slope / expm1(self.rate * (t - low)) if t < high or (left and t == high) else -slope
        if conditional:
            result -= slope / expm1(self.rate * (t - self.start))
        return result


def maximize_scale(surveys, tolerance=1e-11):
    intervals = [(item.relative, item.interval) for item in surveys if item.interval]
    if not intervals:
        return 0.0, 0.0
    low = max(bounds[0] / shape for shape, bounds in intervals)
    high = max(bounds[1] / shape for shape, bounds in intervals)

    def slope(x, left):
        return sum(item.derivative(x, left=left) for item in surveys)

    breakpoints = {item.start / item.relative for item in surveys}
    breakpoints.update(bounds[1] / shape for shape, bounds in intervals)
    for value in sorted(breakpoints):
        if low < value <= high and slope(value, True) >= 0 >= slope(value, False):
            return value, value
    while high - low > tolerance:
        mid = (low + high) / 2
        if slope(mid, False) > 0:
            low = mid
        else:
            high = mid
    return low, high


def deficit(scale, bounds):
    return sum(weight * max(scale - change, 0) for change, weight in bounds)


def upper_limit(limit, bounds):
    """Solve the continuous linear-spline equation with exact arithmetic."""
    knots = sorted(bounds)
    assert knots and limit > 0
    current, slope = knots[0]
    for knot, weight in knots[1:]:
        increase = slope * (knot - current)
        if limit <= increase:
            return current + limit / slope
        limit -= increase
        current = knot
        slope += weight
    return current + limit / slope


def gamma_tail(count, value):
    factor = total = exp(-value)
    for j in range(1, count):
        factor *= value / j
        total += factor
    return total


def gamma_limit(count, alpha):
    a, b = 0.0, float(count)
    while gamma_tail(count, b) > alpha:
        b *= 2
    for _ in range(55):
        midpoint = (a + b) / 2
        if gamma_tail(count, midpoint) > alpha:
            a = midpoint
        else:
            b = midpoint
    return b


def dyadic_oldest_cells(age, start, multiplier, width):
    """Exact cell masses for rate multiplier * ln(2), integer ages."""
    exposure = max(age - start, 0)
    cells = [(None, Fraction(1, 2 ** (multiplier * exposure)))]
    for left in range(start, age, width):
        right = left + width
        no_older = Fraction(1, 2 ** (multiplier * max(age - right, 0)))
        none_above_left = Fraction(1, 2 ** (multiplier * (age - left)))
        cells.append(((left, right), no_older - none_above_left))
    return cells
