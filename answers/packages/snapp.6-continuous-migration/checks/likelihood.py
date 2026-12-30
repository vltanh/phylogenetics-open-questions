"""Rational bounds for unlinked biallelic counts with migration and pulses."""

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb, prod
from pathlib import Path

ZERO, ONE = Q(0), Q(1)


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def number(value):
    require(type(value) in (Q, int, str), "Supply a rational number as a string or integer")
    result = Q(value)
    require(result >= 0, "Rates, probabilities and durations must be nonnegative")
    return result


def vector(values, n):
    require(isinstance(values, (list, tuple)) and len(values) == n, "Wrong vector length")
    return tuple(map(number, values))


def matrix(rows, m, n):
    require(isinstance(rows, (list, tuple)) and len(rows) == m, "Wrong matrix height")
    return tuple(vector(row, n) for row in rows)


@dataclass(frozen=True)
class Rates:
    reset: tuple
    coal: tuple
    jump: tuple

    @classmethod
    def parse(cls, data, p):
        coal = vector(data["coal"], p)
        reset = matrix(data["reset"], p, 2)
        jump = matrix(data.get("jump", [[0] * p] * p), p, p)
        require(all(row[i] == 0 for i, row in enumerate(jump)), "Migration diagonal must vanish")
        return cls(reset, coal, jump)

    def clock(self, n):
        base = max(sum(r) + sum(j) for r, j in zip(self.reset, self.jump))
        return n * (base + max(self.coal) * max(n - 1, 0) / 2) or ONE

    def isolated(self):
        return not any(map(any, self.jump))


@dataclass(frozen=True)
class Period:
    rates: Rates
    duration: Q
    parents: tuple

    @classmethod
    def parse(cls, data, p):
        identity = [[int(i == j) for j in range(p)] for i in range(p)]
        parents = matrix(data.get("parents", identity), p, p)
        require(all(sum(row) == 1 for row in parents), "Each parental row must sum to one")
        return cls(Rates.parse(data, p), number(data["time"]), parents)


def solve(a, b):
    """Solve a square rational system, failing if there is no unique solution."""
    m = [list(row) + [z] for row, z in zip(a, b)]
    n = len(m)
    for k in range(n):
        pivot = next((i for i in range(k, n) if m[i][k]), None)
        require(pivot is not None, "The ancestral migration and reset system is singular")
        m[k], m[pivot] = m[pivot], m[k]
        m[k] = [v / m[k][k] for v in m[k]]
        for i in range(n):
            if i != k and m[i][k]:
                m[i] = [v - m[i][k] * w for v, w in zip(m[i], m[k])]
    return tuple(row[-1] for row in m)


def dissipation(rates):
    """Find positive weights for the one-lineage drift test."""
    p = len(rates.coal)
    totals = tuple(map(sum, rates.reset))
    if min(totals) > 0:
        return (ONE,) * p, min(totals)
    matrix_rows = [[totals[i] + sum(row) if i == j else -r for j, r in enumerate(row)]
                   for i, row in enumerate(rates.jump)]
    times = solve(matrix_rows, [ONE] * p)
    require(min(times) > 0, "No positive lifetime certificate")
    weights = tuple(t / min(times) for t in times)
    rho = ONE / max(times)
    for i, row in enumerate(rates.jump):
        lhs = totals[i] * weights[i] + sum(r * (weights[i] - weights[j])
                                         for j, r in enumerate(row))
        require(lhs >= rho * weights[i], "Failed lifetime inequality")
    return weights, rho


def change(x, i, delta):
    return x[:i] + (x[i] + delta,) + x[i+1:]


@lru_cache(maxsize=32768)
def transitions(rates, clock, x):
    """A missing row mass is a rejected allele assignment."""
    out = defaultdict(Q)
    hold = clock
    for i, count in enumerate(x):
        if count == 0:
            continue
        d, allele = divmod(i, 2)
        row = rates.jump[d]
        half = rates.coal[d] / 2
        release = rates.reset[d][allele] + half * (count - 1)
        kill = rates.reset[d][1 - allele] + half * x[i ^ 1]
        hold -= count * (release + kill + sum(row))
        y = change(x, i, -1)
        if release:
            out[y] += count * release
        for j, r in enumerate(row):
            if r:
                out[change(y, 2*j + allele, 1)] += count * r
    require(hold >= 0, "Clock smaller than the event rate")
    if hold:
        out[x] += hold
    return tuple((y, p / clock) for y, p in out.items())


def advance(dist, kernel):
    out = defaultdict(Q)
    for x, mass in dist.items():
        for y, p in kernel(x):
            out[y] += mass * p
    return out


@lru_cache(maxsize=8192)
def route(parents, x):
    """Assign parents successively, adding equal partial counts at each draw."""
    zero = (0,) * len(x)
    dist = {zero: ONE}
    for i, count in enumerate(x):
        d, allele = divmod(i, 2)
        for _ in range(count):
            next_dist = defaultdict(Q)
            for j, p in enumerate(parents[d]):
                if p:
                    for y, mass in dist.items():
                        next_dist[change(y, 2*j + allele, 1)] += p * mass
            dist = next_dist
    return tuple(dist.items())


@lru_cache(maxsize=256)
def poisson(q, allowance):
    """Return rational subprobabilities and the missing mass budget."""
    require(q >= 0 and allowance > 0, "Invalid Poisson request")
    weights = [ONE]
    prefix = ONE
    while True:
        k = len(weights) - 1
        first = weights[-1] * q / (k + 1)
        ratio = q / (k + 2)
        if ratio < 1:
            tail = first / (1 - ratio)
            norm = prefix + tail
            if tail <= allowance * norm:
                return tuple(w / norm for w in weights), tail / norm
        weights.append(first)
        prefix += first


def propagate(dist, period, n, allowance):
    clock = period.rates.clock(n)
    weights, error = poisson(clock * period.duration, allowance)
    kernel = lambda x: transitions(period.rates, clock, x)
    acc = defaultdict(Q)
    uncertainty = error * sum(dist.values())
    for k, w in enumerate(weights):
        if k:
            dist = advance(dist, kernel)
        for x, p in dist.items():
            acc[x] += w * p
    return advance(acc, lambda x: route(period.parents, x)), uncertainty


def isolated_value(rates, x):
    def rising(a, c, k):
        return prod((a + c * j / 2 for j in range(k)), start=ONE)

    result = ONE
    for i, (a, b) in enumerate(rates.reset):
        c = rates.coal[i]
        n0, n1 = x[2*i:2*i+2]
        result *= rising(a, c, n0) * rising(b, c, n1) / rising(a + b, c, n0 + n1)
    return result


def terminal(dist, rates, n, allowance):
    if rates.isolated():
        value = sum((p * isolated_value(rates, x) for x, p in dist.items()), ZERO)
        return value, value
    empty = (0,) * (2 * len(rates.coal))
    clock = rates.clock(n)
    while True:
        lo = dist.get(empty, ZERO)
        hi = sum(dist.values(), ZERO)
        if hi - lo <= allowance:
            return lo, hi
        dist = advance(dist, lambda x: transitions(rates, clock, x))


@dataclass(frozen=True)
class Model:
    periods: tuple
    root: Rates

    @classmethod
    def parse(cls, data):
        p = len(data["root"]["coal"])
        require(p > 0, "Supply a population")
        root = Rates.parse(data["root"], p)
        dissipation(root)
        return cls(tuple(Period.parse(s, p) for s in data.get("periods", [])), root)

    def readout(self, x, tol):
        require(len(x) == 2 * len(self.root.coal) and
                all(type(n) is int and n >= 0 for n in x), "Invalid sample counts")
        require(isinstance(tol, Q) and tol > 0, "Supply a positive rational tolerance")
        n = sum(x)
        mult = prod(comb(i + j, j) for i, j in zip(x[::2], x[1::2]))
        allowance = tol / ((len(self.periods) + 1) * mult)
        dist, missing = {tuple(x): ONE}, ZERO
        for period in self.periods:
            dist, error = propagate(dist, period, n, allowance)
            missing += error
        lo, hi = terminal(dist, self.root, n, allowance)
        interval = mult * lo, min(ONE, mult * (hi + missing))
        require(0 <= interval[0] <= interval[1] <= 1 and interval[1] - interval[0] <= tol,
                "Inconsistent likelihood bounds")
        return interval

    def site(self, data, tol):
        rows = data["counts"]
        require(all(len(pair) == 2 for pair in rows), "Supply paired allele counts")
        x = tuple(z for pair in rows for z in pair)
        value = self.readout(x, tol)
        condition = data.get("variable_only", False)
        require(type(condition) is bool, "variable_only must be Boolean")
        if not condition:
            return value
        require(sum(x[::2]) > 0 and sum(x[1::2]) > 0,
                "Conditioning requires a variable marker")
        sizes = [sum(pair) for pair in rows]
        zero = tuple(z for n in sizes for z in (n, 0))
        one = tuple(z for n in sizes for z in (0, n))
        lo0, hi0 = self.readout(zero, tol)
        lo1, hi1 = self.readout(one, tol)
        require(hi0 + hi1 < 1, "Positive variable-site probability is uncertified")
        return value[0] / (1 - lo0 - lo1), min(ONE, value[1] / (1 - hi0 - hi1))

    def panel(self, sites, tol):
        bounds = [self.site(site, tol) for site in sites]
        return tuple(prod((v[i] for v in bounds), start=ONE) for i in (0, 1))


def posterior(prior, bounds):
    require(len(prior) == len(bounds), "Wrong prior length")
    masses = [(w * lo, w * hi) for w, (lo, hi) in zip(prior, bounds)]
    low, high = (sum(v[i] for v in masses) for i in (0, 1))
    require(low > 0, "Positive evidence is uncertified")
    return [(lo / high, min(ONE, hi / low)) for lo, hi in masses]


def outward(bounds, digits):
    """Decimal display with lower endpoints rounded down and upper endpoints up."""
    scale = 10 ** digits
    def show(n):
        return f"{n // scale}.{n % scale:0{digits}d}"

    result = []
    for lo, hi in bounds:
        a = (lo.numerator * scale) // lo.denominator
        b = -((-hi.numerator * scale) // hi.denominator)
        result.append([show(a), show(b)])
    return result


def evaluate(data):
    tol = number(data["tolerance"])
    require(0 < tol < 1, "Tolerance must lie strictly between zero and one")
    specs = data["models"]
    require(specs and data["sites"], "Supply models and observations")
    models = [Model.parse(m) for m in specs]
    prior = [number(m.get("prior", 1)) for m in specs]
    bounds = [m.panel(data["sites"], tol) for m in models]
    digits = data.get("digits", 12)
    require(type(digits) is int and 1 <= digits <= 100, "Unsupported display precision")
    result = {"likelihood": outward(bounds, digits)}
    if len(models) > 1:
        result["posterior"] = outward(posterior(prior, bounds), digits)
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    try:
        result = evaluate(json.loads(args.file.read_text(), parse_float=Q))
    except (ValueError, TypeError, ZeroDivisionError, KeyError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
