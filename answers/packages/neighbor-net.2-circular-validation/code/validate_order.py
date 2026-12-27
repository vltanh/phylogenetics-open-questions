"""Simultaneous diagnostics for ordered pair distances and nonnegative split graphs."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt


_EMPTY = (float("-inf"), (-1, -1))


class RangeMaximum:
    """Point increase and half-open interval maximum."""

    def __init__(self, length):
        self.capacity = 1 << (length - 1).bit_length()
        self.tree = [_EMPTY] * (2 * self.capacity)

    def increase(self, index, value):
        node = self.capacity + index
        if value <= self.tree[node]:
            return
        self.tree[node] = value
        while node > 1:
            node //= 2
            self.tree[node] = max(self.tree[2 * node], self.tree[2 * node + 1])

    def maximum(self, start, stop):
        start += self.capacity
        stop += self.capacity
        largest = _EMPTY
        while start < stop:
            if start % 2:
                largest = max(largest, self.tree[start])
                start += 1
            if stop % 2:
                stop -= 1
                largest = max(largest, self.tree[stop])
            start //= 2
            stop //= 2
        return largest


def _number(x):
    try:
        return Fraction(x)
    except (TypeError, ValueError, ZeroDivisionError, OverflowError) as exc:
        raise ValueError("expected a finite number") from exc


def _inputs(distance, epsilon):
    n = len(distance)
    if n < 4 or any(len(row) != n for row in distance):
        raise ValueError("expected a square distance array on at least four taxa")
    rows = tuple(tuple(map(_number, row)) for row in distance)
    e = _number(epsilon)
    if e < 0:
        raise ValueError("epsilon must be nonnegative")
    if any(rows[i][i] != 0 for i in range(n)):
        raise ValueError("the distance diagonal must be zero")
    if any(rows[i][j] != rows[j][i] for i, j in combinations(range(n), 2)):
        raise ValueError("the distance array must be symmetric")
    return rows, e


def split_weights(distance):
    """Signed split coordinates, keyed by the two gap indices."""
    n = len(distance)
    distance = tuple(tuple(map(_number, row)) for row in distance)
    result = {}
    for i, j in combinations(range(n), 2):
        after_i, after_j = (i + 1) % n, (j + 1) % n
        result[i, j] = (
            distance[i][j] + distance[after_i][after_j]
            - distance[i][after_j] - distance[after_i][j]
        ) / 2
    return result


def strongest_crossing(n, weights):
    """Return a crossing that maximizes the smaller weight, or None."""
    by_start = RangeMaximum(n)
    by_end = RangeMaximum(n)
    for i, j in sorted(weights, key=lambda chord: (-weights[chord], chord)):
        largest_end, chord = by_start.maximum(i + 1, j)
        if largest_end > j:
            return (i, j), chord
        largest_negative_start, chord = by_end.maximum(i + 1, j)
        if largest_negative_start > -i:
            return (i, j), chord
        by_start.increase(i, (j, (i, j)))
        by_end.increase(j, (-i, (i, j)))
    return None


def quartet_gap(distance, quartet):
    """Largest minus second-largest of the three opposing-pair sums."""
    a, b, c, e = quartet
    sums = sorted((
        distance[a][b] + distance[c][e],
        distance[a][c] + distance[b][e],
        distance[a][e] + distance[b][c],
    ))
    return sums[2] - sums[1]


@dataclass
class Validation:
    weights: dict
    half_width: object
    order_failures: tuple
    crossing: tuple
    quartet: tuple
    gap: object
    rejects_additivity: bool


def validate(distance, epsilon):
    """Use distances already indexed in the reported order and a common radius."""
    distance, epsilon = _inputs(distance, epsilon)
    n = len(distance)
    weights = split_weights(distance)
    failing = tuple(chord for chord, value in weights.items() if value < -2 * epsilon)
    crossing = strongest_crossing(n, weights)
    gaps = sorted(crossing[0] + crossing[1])
    quartet = tuple((gap + 1) % n for gap in gaps)
    gap = quartet_gap(distance, quartet)
    return Validation(weights, 2 * epsilon, failing, crossing, quartet, gap, gap > 4 * epsilon)


def _sqrt_upper(x):
    """Rational ceiling on a binary grid with at least 90 bits of relative precision."""
    q = Fraction(x)
    if q < 0:
        raise ValueError("negative radicand")
    shift = max(0, (q.denominator.bit_length() - q.numerator.bit_length()) // 2)
    scale = 1 << (96 + shift)
    num, den = q.numerator * scale**2, q.denominator
    m = isqrt(num // den)
    return Fraction(m + (m * m * den < num), scale)


def _log_small(x):
    """Upper sum for log(x) on [1, 2] by an atanh series and a geometric tail."""
    t = (x - 1) / (x + 1)
    power, result = t, Fraction(0)
    for k in range(32):
        result += power / (2*k + 1)
        power *= t*t
    return 2 * (result + power / (65 * (1 - t*t)))


def bounded_radius(n, observations, bound, alpha):
    """Conservative Hoeffding radius for independent bounded matrix observations."""
    bound, alpha = _number(bound), _number(alpha)
    if not isinstance(n, int) or not isinstance(observations, int):
        raise ValueError("n and sample size must be integers")
    if n < 4 or observations < 1 or bound < 0 or not 0 < alpha < 1:
        raise ValueError("invalid radius parameters")
    x = n * (n - 1) / alpha
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 1 << k:
        k -= 1
    upper = k * _log_small(Fraction(2)) + _log_small(x / (1 << k))
    return bound * _sqrt_upper(upper / (2 * observations))


def isolation(distance, side):
    """Minimum opposition contrast over repeated pairs on each side of a named split."""
    d, _ = _inputs(distance, 0)
    labels = frozenset(range(len(d)))
    side = frozenset(side)
    if not side or not side < labels or any(not isinstance(i, int) for i in side):
        raise ValueError("expected a nonempty proper subset of the indices")
    pairs = combinations_with_replacement
    return min(
        max(0, d[a][c] + d[b][e] - d[a][b] - d[c][e],
            d[a][e] + d[b][c] - d[a][b] - d[c][e]) * Fraction(1, 2)
        for a, b in pairs(side, 2) for c, e in pairs(labels - side, 2)
    )


@dataclass
class TreeReport:
    quartet: tuple
    gap: Fraction
    triangle: tuple
    excess: Fraction
    rejects_tree: bool


def global_checks(distance, epsilon):
    """Test all distinct quartets and all triangle inequalities, allowing repeated labels."""
    d, e = _inputs(distance, epsilon)
    labels = range(len(d))
    gap, q = max((quartet_gap(d, x), x) for x in combinations(labels, 4))
    excess, triple = max((d[i][j] - d[i][k] - d[k][j], (i, j, k))
                         for i, j, k in product(labels, repeat=3))
    return TreeReport(q, gap, triple, excess, gap > 4*e or excess > 3*e)


def passing_orders(distance, epsilon):
    """Yield a representative per rotation and reversal passing the signed test. Factorial time."""
    d, e = _inputs(distance, epsilon)
    for tail in permutations(range(1, len(d))):
        if tail[0] > tail[-1]:
            continue
        order = (0,) + tail
        arranged = [[d[i][j] for j in order] for i in order]
        if min(split_weights(arranged).values()) >= -2*e:
            yield order


@dataclass
class GraphReport:
    signed: Validation
    weights: dict
    fitted_half_width: Fraction
    squared_loss: Fraction
    dual: dict
    dual_gap: Fraction
    rejects_residual: bool

    def interval(self, chord):
        """Nonnegative band for a coordinate of the population projection in the reported order."""
        x = self.weights[chord]
        return max(0, x - self.fitted_half_width), x + self.fitted_half_width


def validate_graph(distance, epsilon, weights, dual=None):
    """Certify graph intervals using exact rational residuals and a checked dual witness.

    Chords absent from weights have weight zero. The optional dual maps all unordered
    pair indices to residual-like values. The default shifts the graph residual by
    the least nonnegative constant making all split sums nonnegative, and compares
    the resulting bound with the one obtained from the zero dual.
    """
    d, e = _inputs(distance, epsilon)
    signed = validate(d, e)
    pairs = tuple(signed.weights)
    if not set(weights) <= set(pairs):
        raise ValueError("an invalid chord is present")
    w = {p: _number(weights.get(p, 0)) for p in pairs}
    if min(w.values()) < 0:
        raise ValueError("displayed weights must be nonnegative")

    def edges(p):
        a, b = p
        return (x for x in pairs if (a < x[0] <= b) != (a < x[1] <= b))

    g = dict.fromkeys(pairs, Fraction(0))
    for p, weight in w.items():
        if weight:
            for x in edges(p):
                g[x] += weight
    r = {(i, j): g[i, j] - d[i][j] for i, j in pairs}
    loss = sum(v*v for v in r.values())
    supplied = dual is not None
    if supplied:
        if set(dual) != set(pairs):
            raise ValueError("a dual must specify every unordered taxon pair")
        z = {p: _number(dual[p]) for p in pairs}
    else:
        n = len(d)
        shift = max(0, max(-sum(r[x] for x in edges((i, j))) / ((j-i)*(n-j+i))
                           for i, j in pairs))
        z = {x: r[x] + shift for x in pairs}
    if any(sum(z[x] for x in edges(p)) < 0 for p in pairs):
        raise ValueError("dual has a negative split sum")
    gap = sum((r[x] - z[x])**2 + 2*z[x]*g[x] for x in pairs)
    if not supplied and gap > loss:
        z = dict.fromkeys(pairs, Fraction(0))
        gap = loss
    radius = e + _sqrt_upper(len(pairs) * e*e)/2 + _sqrt_upper(gap)
    return GraphReport(signed, w, radius, loss, z, gap, loss - gap > len(pairs)*e*e)
