"""Likelihood enclosures and joint search over a finite family of continuous parameter rectangles."""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product

from linked import Engine, Estimate, Model, rational


def vector(net):
    for ts in net.time:
        yield from ts
    for parents, g in zip(net.parents, net.gamma):
        if len(parents) == 2:
            yield g
    yield from net.gaps
    yield net.refresh


def settings(net, values):
    it = iter(values)
    times = tuple(tuple(next(it) for _ in p) for p in net.parents)
    gamma = tuple(next(it) if len(p) == 2 else net.gamma[i] for i, p in enumerate(net.parents))
    gaps = tuple(next(it) for _ in net.gaps)
    refresh = next(it)
    if list(it):
        raise ValueError("parameter vector is too long")
    return replace(net, time=times, gamma=gamma, gaps=gaps, refresh=refresh)


@dataclass(frozen=True)
class Region:
    low: Model
    high: Model

    def __post_init__(self):
        x, u = self.low, self.high
        if (x.parents != u.parents or x.origin != u.origin or len(x.gaps) != len(u.gaps)
                or any(a > b for a, b in zip(vector(x), vector(u)))):
            raise ValueError("incompatible corners")

    def cells(self, r):
        if type(r) is not int or r < 0:
            raise ValueError("resolution must be a nonnegative integer")
        corners = tuple(zip(vector(self.low), vector(self.high)))
        dims = [i for i, (x, y) in enumerate(corners) if x < y]
        for index in product(range(r + 1), repeat=len(dims)):
            left, right = list(vector(self.low)), list(vector(self.high))
            for j, i in zip(index, dims):
                a, b = corners[i]
                left[i] = a + (b - a) * j / (r + 1)
                right[i] = a + (b - a) * (j + 1) / (r + 1)
            yield Region(settings(self.low, left), settings(self.low, right))

    def base(self, n, m, k):
        return (self.high.budget(n, m)
                + n * (1 - self.low.refresh / self.high.intensity(n)) ** k)

    def cost(self, n, m, k):
        u = self.high
        excess = u.intensity(n) / self.low.intensity(n)
        total = k * excess
        for times in u.time:
            if len(times) == 2:
                total += n
            total += sum(2 * u.intensity(n) * t + m * excess for t in times)
        return total

    def tolerance(self, n, m, k, r):
        return self.base(n, m, k) + self.cost(n, m, k) / (r + 1)

    def width(self, n, m, k):
        x, u = self.low, self.high
        a, b = x.intensity(n), u.intensity(n)
        drift = 1 - a / b
        variation = k * drift
        for i, (lo, hi) in enumerate(zip(x.time, u.time)):
            if len(lo) == 2:
                variation += n * (u.gamma[i] - x.gamma[i])
            variation += sum(b * t - a * s + m * drift for s, t in zip(lo, hi))
        return self.base(n, m, k) + variation


@dataclass(frozen=True)
class Fit:
    name: str
    model: Model
    trial: Estimate
    bound: Q

    @property
    def deficit(self):
        return self.bound - self.trial.lower


def horizons(regions, data, delta):
    """Choose common rational error budgets. The resulting Cartesian grid may be large."""
    delta = rational(delta)
    if not regions or delta <= 0:
        raise ValueError("use a nonempty family and a positive tolerance")
    n, j = len(data), 0
    while any(B.base(n, j, j) >= delta / 4 for B in regions.values()):
        j = max(1, 2 * j)
    r = max(int(4 * B.cost(n, j, j) / delta) for B in regions.values())
    return j, r


def grid_fit(regions, data, m, k, r):
    """Maximize the finite score, reporting the sharpest bound from the local cell widths."""
    best, bound = None, Q()
    for name, region in regions.items():
        for cell in region.cells(r):
            trial = Engine(cell.low, data).evaluate(m, k)
            width = cell.width(len(data), m, k)
            bound = max(bound, trial.value + width)
            if best is None or trial.value > best[2].value:
                best = name, cell.low, trial
    if best is None:
        raise ValueError("empty search")
    return Fit(*best, min(bound, Q(1)))


def discrete_fit(models, data, m):
    """Compare fully specified network hypotheses using exact root elimination."""
    trials = {name: Engine(net, data).evaluate(m) for name, net in models.items()}
    if not trials:
        raise ValueError("empty search")
    best = max(trials, key=lambda name: trials[name].value)
    return Fit(best, models[best], trials[best], max(x.upper for x in trials.values())), trials
