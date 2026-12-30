"""Cross-check the count recursion with labelled events and independent identities."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path

from likelihood import (Model, Period, Rates, dissipation, evaluate, isolated_value,
                        outward, poisson, route, transitions)


def counts(slots, p):
    return tuple(slots.count(j) for j in range(2 * p))


def labelled(slots, r, clock):
    """Enumerate individual resets, jumps and unordered coalescing pairs."""
    good = defaultdict(Q)
    hold, killed = clock, Q(0)
    for i, tag in enumerate(slots):
        d, a = divmod(tag, 2)
        rest = slots[:i] + slots[i+1:]
        for b, rate in enumerate(r.reset[d]):
            hold -= rate
            if a == b:
                good[rest] += rate
            else:
                killed += rate
        for j, rate in enumerate(r.jump[d]):
            hold -= rate
            good[rest + (2 * j + a,)] += rate
    for i, j in combinations(range(len(slots)), 2):
        d = slots[i] // 2
        if d != slots[j] // 2:
            continue
        hold -= r.coal[d]
        if slots[i] == slots[j]:
            good[slots[:i] + slots[i+1:]] += r.coal[d]
        else:
            killed += r.coal[d]
    good[slots] += hold
    out = defaultdict(Q)
    for state, rate in good.items():
        if rate:
            out[counts(state, len(r.coal))] += rate / clock
    assert hold >= 0 and sum(out.values()) + killed / clock == 1
    return out


def site_row(slots, r, f):
    """Generator using forward substitution rates with the ancestral allele summed."""
    value = Q(0)
    for i, tag in enumerate(slots):
        d, a = divmod(tag, 2)
        rest = slots[:i] + slots[i+1:]
        value += r.reset[d][a] * f(rest + (tag ^ 1,)) - r.reset[d][1-a] * f(slots)
        for j, rate in enumerate(r.jump[d]):
            value += rate * (f(rest + (2*j + a,)) - f(slots))
    for i, j in combinations(range(len(slots)), 2):
        if slots[i] // 2 == slots[j] // 2:
            after = f(slots[:i] + slots[i+1:]) if slots[i] == slots[j] else Q(0)
            value += r.coal[slots[i] // 2] * (after - f(slots))
    return value


def labelled_checks():
    data = dict(reset=[[1, "1/3"], ["1/4", "3/4"]], coal=[2, 3],
                jump=[[0, "2/3"], ["1/7", 0]], time="1/2",
                parents=[["2/5", "3/5"], ["5/7", "2/7"]])
    period = Period.parse(data, 2)
    r, parents = period.rates, period.parents
    c = r.clock(4)
    frequencies = (Q(1, 4), Q(3, 4), Q(2, 3), Q(1, 3))
    prob = lambda s: prod((frequencies[j] for j in s), start=Q(1))
    for n in range(5):
        for slots in product(range(4), repeat=n):
            x = counts(slots, 2)
            row = dict(transitions(r, c, x))
            assert row == labelled(slots, r, c)
            value = sum(w * prod(a**k for a, k in zip(frequencies, y)) for y, w in row.items())
            assert c * (value - prob(slots)) == site_row(slots, r, prob)
            pulse = defaultdict(Q)
            for dest in product(range(2), repeat=n):
                y = tuple(2 * d + t % 2 for t, d in zip(slots, dest))
                pulse[counts(y, 2)] += prod(parents[t//2][d] for t, d in zip(slots, dest))
            assert dict(route(parents, x)) == pulse and sum(pulse.values()) == 1


def det(rows):
    total = Q(0)
    for p in permutations(range(len(rows))):
        inversions = sum(i > j for i, j in combinations(p, 2))
        total += (-1)**inversions * prod(row[i] for row, i in zip(rows, p))
    return total


def red_moments(r, n):
    """All-red moments in two demes, by degree and Cramer's rule."""
    values = {(0, 0): Q(1)}
    for k in range(1, n + 1):
        matrix, rhs = [], []
        for i in range(k + 1):
            row, value = [Q(0)] * (k + 1), Q(0)
            for d, count in enumerate((i, k - i)):
                if count == 0:
                    continue
                mig = r.jump[d][1-d] * count
                coal = comb(count, 2) * r.coal[d]
                row[i] += count * sum(r.reset[d]) + coal + mig
                row[i + 2*d - 1] -= mig
                before = (i - 1 + d, k - i - d)
                value += (r.reset[d][1] * count + coal) * values[before]
            matrix.append(row)
            rhs.append(value)
        denom = det(matrix)
        assert denom
        for j in range(k + 1):
            replaces = [row[:j] + [b] + row[j+1:] for row, b in zip(matrix, rhs)]
            values[j, k - j] = det(replaces) / denom
    return values


def mixed(x, moments):
    a, b, c, d = x
    return comb(a+b, b) * comb(c+d, d) * sum(
        (-1)**(i+j) * comb(a, i) * comb(c, j) * moments[b+i, d+j]
        for i in range(a+1) for j in range(c+1))


def root_checks():
    tol = Q(1, 10**8)
    for reset, jump in [
        ([[1, 3], [2, 1]], [[0, 0], [0, 0]]),
        ([[1, 3], [2, 1]], [[0, 1], ["1/2", 0]]),
        ([[0, 0], [2, 1]], [[0, 3], [1, 0]]),
    ]:
        root = dict(reset=reset, coal=[1, 3], jump=jump)
        model = Model.parse({"root": root})
        moments = red_moments(model.root, 3)
        total = 0
        for b, d in product(range(3), range(2)):
            x = (2-b, b, 1-d, d)
            expected = mixed(x, moments)
            lo, hi = model.readout(x, tol)
            assert lo <= expected <= hi <= lo + tol
            if model.root.isolated():
                assert lo == hi == comb(2, b) * isolated_value(model.root, x)
            total += expected
        assert total == 1
        assert model.readout((0, 0, 0, 0), tol) == (1, 1)
    bad = Rates.parse(dict(coal=[1, 3], reset=[[0, 0], [0, 1]]), 2)
    try:
        dissipation(bad)
    except ValueError:
        pass
    else:
        raise AssertionError("Closed reset-free class accepted")


def exponential(x):
    """Alternating-series bounds for exp(-x) with 0 <= x <= 4."""
    assert 0 <= x <= 4
    partial = sum((-x)**k / factorial(k) for k in range(60))
    return partial, partial + x**60 / factorial(60)


def transient_checks():
    data = json.loads(Path(__file__).with_name("example.json").read_text())
    tol = Q(data["tolerance"])
    site = data["sites"][0]
    bounds = []
    for index, spec in enumerate(data["models"]):
        model = Model.parse(spec)
        lo, hi = model.site(site, tol)
        bounds.append((lo, hi))
        if index == 0:
            corr = [Q(3, 4) * z for z in exponential(Q(1, 2))]
        else:
            corr = [Q(3, 7) + Q(3, 10) * a + Q(3, 140) * b
                    for a, b in zip(exponential(Q(1)), exponential(Q(7, 2)))]
        expected = [(1-z) / 4 for z in reversed(corr)]
        assert lo <= expected[0] <= expected[1] <= hi <= lo + tol
        conditional = model.site(dict(site, variable_only=True), tol)
        assert conditional[0] <= Q(1, 2) <= conditional[1]
        first = model.periods[0]
        half = replace(first, duration=first.duration / 2)
        identity = ((Q(1), Q(0)), (Q(0), Q(1)))
        split = replace(model, periods=(replace(half, parents=identity), half))
        a, b = split.site(site, tol)
        assert a <= expected[0] <= expected[1] <= b

        class FasterClock(Rates):
            def clock(self, n):
                return 2 * super().clock(n)

        padded = FasterClock(first.rates.reset, first.rates.coal, first.rates.jump)
        same = replace(model, periods=(replace(first, rates=padded),))
        a, b = same.site(site, tol)
        assert a <= expected[0] <= expected[1] <= b
        a, b = model.panel([site, site], tol)
        assert a <= expected[0]**2 <= expected[1]**2 <= b

    assert bounds[1][1] < bounds[0][0]
    displayed = evaluate(data)
    assert displayed["likelihood"] == outward(bounds, 12)
    assert displayed["posterior"][0] == ["0.542109745092", "0.542109745093"]
    for result, (a, b) in zip(displayed["likelihood"], bounds):
        assert Q(result[0]) <= a <= b <= Q(result[1])

    for q in (Q(0), Q(1, 2), Q(2), Q(11, 2), Q(55)):
        weights, err = poisson(q, tol)
        assert 0 <= err <= tol and sum(weights) + err == 1
        assert all(w >= 0 for w in weights)


def pulse_checks():
    rates = dict(coal=[2, 2], reset=[[1, 3], [3, 1]])
    pulse = dict(rates, time=0, parents=[["1/4", "3/4"], [1, 0]])
    model = Model.parse(dict(periods=[pulse], root=rates))
    tol = Q(1, 10**7)
    assert model.readout((0, 1, 0, 0), tol) == (Q(3, 8),) * 2
    assert model.readout((0, 0, 0, 1), tol) == (Q(3, 4),) * 2
    identity = dict(rates, time=0)
    assert Model.parse(dict(periods=[identity], root=rates)).readout(
        (1, 1, 0, 0), tol) == (Q(3, 10),) * 2

    for change in ({"coal": [-1, 0]}, {"jump": [[0, 1], [0, 1]]},
                   {"parents": [[1, 1], [0, 1]]}, {"time": -1}):
        try:
            Period.parse(dict(pulse, **change), 2)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid period accepted")



def snapp_check():
    """Evaluate the original SNAPP matrix and hypergeometric join on a tree."""
    from decimal import Decimal, localcontext

    def dec(x):
        return Decimal(x.numerator) / Decimal(x.denominator)

    u, v, t = Q(1, 3), Q(3, 7), Q(1, 4)

    def product_row(distribution, c):
        out = defaultdict(Decimal)
        for (n, r), p in distribution.items():
            out[n, r] -= p * dec(n * (n-1) * c/2 + (n-r)*v + r*u)
            if r > 0:
                out[n, r-1] += p * dec((n-r+1)*v)
            if r > 1:
                out[n-1, r-1] += p * dec(n*(r-1)*c/2)
            if r < n:
                out[n, r+1] += p * dec((r+1)*u)
            if r < n-1:
                out[n-1, r] += p * dec(n*(n-r-1)*c/2)
        return out

    def exponentiate(distribution, c, duration):
        total = defaultdict(Decimal, distribution)
        for k in range(1, 400):
            distribution = {x: p * dec(duration / k)
                            for x, p in product_row(distribution, c).items()}
            for x, p in distribution.items():
                total[x] += p
            if max(map(abs, distribution.values())) < Decimal("1e-78"):
                return total
        raise AssertionError("Taylor series has not settled")

    def join(a, b):
        out = defaultdict(Decimal)
        for (n, r), p in a.items():
            for (m, s), q in b.items():
                out[n+m, r+s] += p * q * comb(n, r) * comb(m, s) / comb(n+m, r+s)
        return out

    def root(n, r):
        def rising(x, k):
            return prod(x + j for j in range(k))
        return dec(comb(n, r) * rising(v, r) * rising(u, n-r) / rising(u+v, n))

    reset = [[u, v]] * 3
    tree = Model.parse(dict(root=dict(coal=[2, 2, 2], reset=reset), periods=[
        dict(time=t, coal=[1, 3, 5], reset=reset, parents=[[1,0,0], [1,0,0], [0,0,1]]),
        dict(time=t, coal=[4, 1, 5], reset=reset, parents=[[1,0,0]] * 3)]))
    with localcontext() as context:
        context.prec = 92
        total = Decimal(0)
        for i, j, k in product(range(3), range(2), range(2)):
            a = exponentiate({(2, i): Decimal(1)}, Q(1), t)
            b = exponentiate({(1, j): Decimal(1)}, Q(3), t)
            c = exponentiate({(1, k): Decimal(1)}, Q(5), 2*t)
            ab = exponentiate(join(a, b), Q(4), t)
            expected = sum(p * root(n, r) for (n, r), p in join(ab, c).items())
            total += expected
            lo, hi = tree.readout((2-i, i, 1-j, j, 1-k, k), Q(1, 10**8))
            assert dec(lo) <= expected <= dec(hi)
        assert abs(total - 1) < Decimal("1e-66")


if __name__ == "__main__":
    labelled_checks()
    root_checks()
    transient_checks()
    pulse_checks()
    snapp_check()
    print("Verified labelled transitions, moment equations, pulses and interval likelihoods.")
