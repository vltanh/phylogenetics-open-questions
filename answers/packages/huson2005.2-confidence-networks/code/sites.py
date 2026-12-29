"""Exact comparisons for split intervals from disjoint independent site blocks."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from random import SystemRandom


def _number(x):
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


class Uniform:
    """Dyadic prefixes of a uniform variate, revealed as needed."""

    def __init__(self, rng):
        self.rng = rng
        self.value = self.bits = 0

    def bounds(self, bits):
        if bits > self.bits:
            extra = bits - self.bits
            self.value = (self.value << extra) + self.rng.getrandbits(extra)
            self.bits = bits
        d = 1 << self.bits
        return Fraction(self.value, d), Fraction(self.value + 1, d)

    def le(self, q):
        while True:
            lo, hi = self.bounds(max(32, self.bits))
            if hi <= q:
                return True
            if lo > q:
                return False
            self.bounds(self.bits + 32)


def _side(rank, dimension, target):
    """Compare a randomized rank with the central window, without rounding roots."""
    z = 2 * rank - 1
    if abs(z) < target:
        return 0
    if z < 0:
        return -1 if (-z) ** dimension >= target else 0
    return 1 if z ** dimension > target else 0


def count_band(n, dimension, target, u):
    """Accepted counts for a fixed tie breaker and joint coverage target."""
    accepted = []
    before, mass, denominator = 0, 1, 1 << n
    for k in range(n + 1):
        while True:
            lo, hi = u.bounds(max(32, u.bits))
            left = _side((before + mass * lo) / denominator, dimension, target)
            right = _side((before + mass * hi) / denominator, dimension, target)
            if left == right:
                break
            u.bounds(u.bits + 32)
        if left == 0:
            accepted.append(k)
        if left == 1:
            break
        before += mass
        mass = mass * (n - k) // (k + 1)
    if not accepted:
        return 1, 0
    return accepted[0], accepted[-1]


@dataclass(frozen=True)
class Band:
    """Closed lower endpoint, upper endpoint included exactly when right_closed."""

    left: Fraction
    right: Fraction
    right_closed: bool

    def contains(self, x):
        return self.left <= x and (x < self.right or (x == self.right and self.right_closed))


class SiteInterval:
    """For log distances use the coordinate x = 1 - exp(-2 theta / c)."""

    def __init__(self, affine, dimension, target, rng, *, attenuation=False):
        self.attenuation = attenuation
        self.trials = []
        for a, b in affine:
            a, b = _number(a), _number(b)
            if min(a, b) < 0 or a + b > 1:
                raise ValueError("affine score must increase within [0,1]")
            self.trials.append((a, b, Uniform(rng)))
        self.low, self.high = count_band(len(self.trials), dimension, target, Uniform(rng))

    def contains(self, x):
        """Exact membership for a rational coordinate under an independent bit source."""
        x = _number(x)
        if x < 0 or x > 1 or (self.attenuation and x == 1):
            return False
        k = sum(u.le(a + b * x) for a, b, u in self.trials)
        return self.low <= k <= self.high

    def enclosure(self, bits=64):
        """Return inner and outer bands in the coordinate used by contains()."""
        if type(bits) is not int or bits < 1:
            raise ValueError("bits must be a positive integer")
        lower, upper = [], []
        fixed = 0
        for a, b, u in self.trials:
            if b == 0:
                fixed += u.le(a)
            else:
                l, r = u.bounds(bits)
                lower.append((l - a) / b)
                upper.append((r - a) / b)
        lower.sort()
        upper.sort()
        low, high = self.low - fixed, self.high - fixed
        if low > high or high < 0 or low > len(lower):
            empty = Band(Fraction(1), Fraction(0), False)
            return empty, empty

        def cut(left, right):
            a = left[low - 1] if low > 0 else Fraction(0)
            b = right[high] if high < len(right) else Fraction(2)
            return Band(max(Fraction(0), a), min(Fraction(1), b), b > 1 and not self.attenuation)

        return cut(upper, lower), cut(lower, upper)


def site_network(trials, *, alpha=Fraction(1, 20), rng=None, attenuation=False):
    """Map split identifiers to intervals from separate blocks of affine scores."""
    target = 1 - _number(alpha)
    if not trials or not 0 < target < 1:
        raise ValueError("supply a nonempty family and a level in (0,1)")
    if rng is None:
        rng = SystemRandom()
    return {j: SiteInterval(block, len(trials), target, rng, attenuation=attenuation)
            for j, block in trials.items()}


def mean_network(observations, *, signed=False, **options):
    """Each split has its own disjoint list of bounded observations."""
    def score(y):
        y = _number(y)
        if not (-(int(signed)) <= y <= 1):
            raise ValueError("observation outside the declared range")
        if signed:
            return (2 - y) / 4, Fraction(1, 4)
        return (1 - y) / 2, Fraction(1, 2)

    return site_network({j: [score(y) for y in ys] for j, ys in observations.items()}, **options)


def circular_sites(columns, *, logarithmic=False, **options):
    """Fixed taxon order. Supply complete columns and allocate trials cyclically.

    The raw score uses mismatches. The logarithmic score uses products of
    agreements on successive independent sites. An unmatched final site is unused.
    """
    columns = list(columns)
    n = len(columns[0]) if columns else 0
    if n < 3 or any(len(c) != n or any(x is None for x in c) for c in columns):
        raise ValueError("provide complete columns on the same ordered taxa")
    keys = list(combinations(range(n), 2))
    blocks = {j: [] for j in keys}
    step = 2 if logarithmic else 1
    for k in range(len(columns) // step):
        i, j = keys[k % len(keys)]
        x = columns[k * step]
        if logarithmic:
            y = columns[k * step + 1]
            a = int(x[i] == x[j] and y[i - 1] == y[j - 1])
            b = int(x[i] == x[j - 1] and y[i - 1] == y[j])
            trial = (Fraction(1 + a - b, 2), Fraction(b, 2))
        else:
            d = ((x[i] != x[j]) + (x[i - 1] != x[j - 1])
                 - (x[i] != x[j - 1]) - (x[i - 1] != x[j]))
            trial = (Fraction(4 - d, 8), Fraction(1, 4))
        blocks[i, j].append(trial)
    return site_network(blocks, attenuation=logarithmic, **options)


def single_change_sites(columns, **options):
    """Intervals on all bipartitions for independent binary, single-change columns.

    A key is the tuple of indices on the side excluding taxon 0. Query a
    branch length divided by the known bound on total length. Both storage
    and the family size are exponential in the number of taxa.
    """
    columns = list(columns)
    n = len(columns[0]) if columns else 0
    if n < 3:
        raise ValueError("provide complete columns for at least three taxa")
    keys = [key for r in range(1, n) for key in combinations(range(1, n), r)]
    blocks = {key: [] for key in keys}
    for i, column in enumerate(columns):
        if len(column) != n or any(x is None for x in column) or len(set(column)) > 2:
            raise ValueError("each column must be complete and binary or constant")
        observed = tuple(j for j, value in enumerate(column) if value != column[0])
        key = keys[i % len(keys)]
        blocks[key].append(int(key == observed))
    return mean_network(blocks, **options)
