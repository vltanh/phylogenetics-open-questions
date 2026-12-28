"""Exact comparisons of rate-one clocks, full genealogies and the quartet response."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod
from random import Random

from verify import assert_psd

ONE = F(1)
THIRD = F(1, 3)
PAIRS = ((0, 1), (2, 3))


def routing_probability(row, outcomes, rho):
    """Integrate one ordered assignment over a Dirichlet row via its moments."""
    if not outcomes:
        return ONE
    p = dict(row)
    if rho == 1:
        return p[outcomes[0]] if len(set(outcomes)) == 1 else F(0)
    if rho == 0:
        return prod(p[i] for i in outcomes)
    alpha = (1 - rho) / rho
    c = Counter(outcomes)
    top = prod(alpha * p[i] + j for i, k in c.items() for j in range(k))
    return top / prod(alpha + i for i in range(len(outcomes)))


@cache
def assignments(row, n, rho):
    choices = product([i for i, _ in row], repeat=n)
    items = [(v, routing_probability(row, v, rho)) for v in choices]
    assert all(x >= 0 for _, x in items) and sum(x for _, x in items) == 1
    return [(v, p) for v, p in items if p]


def kernel(rows, survival, rho, reduced=False):
    """Backward evaluation, either by all first-merger clocks or by pair survival."""
    @cache
    def k(z, state):
        occupants = [i for i, a in enumerate(state) if a == z]
        n = len(occupants)
        if z == len(rows):
            assert n == 4
            return THIRD
        pairs = comb(n, 2)
        if not pairs:
            s, hit = ONE, F(0)
        elif reduced and n >= 3:
            return THIRD
        else:
            s = survival[z] ** pairs
            hit = sum(F(i in PAIRS) for i in combinations(occupants, 2)) / pairs
        future = F(0)
        for dest, prob in assignments(rows[z], n, rho):
            moved = list(state)
            for index, parent in zip(occupants, dest):
                moved[index] = parent
            future += prob * k(z + 1, tuple(moved))
        return (1 - s) * hit + s * future
    return lambda a, b, c, d: k(0, (a, b, c, d))


def death_prob(n, m, s):
    """Spectral expansion of the pure-death chain from n lineages to m."""
    rates = [comb(i, 2) for i in range(m, n + 1)]
    return prod(rates[1:]) * sum(
        s**r / prod(u - r for u in rates if u != r) for r in rates)


def merge_histories(trees, target):
    """Keep all internal clades. Each leaf is a bit, and each merge records a union."""
    if len(trees) == target:
        yield trees, ONE
        return
    for i, j in combinations(range(len(trees)), 2):
        a, b = trees[i], trees[j]
        joined = (a[0] | b[0], a[1] + b[1] + (a[0] | b[0],))
        rest = tuple(t for k, t in enumerate(trees) if k not in (i, j))
        for result, prob in merge_histories(rest + (joined,), target):
            yield result, prob / comb(len(trees), 2)


def full_genealogy(rows, survival, rho, starts):
    """Forward propagation until the entire tree has formed, then restriction to the quartet."""
    states = {tuple((z, (1 << i, ())) for i, z in enumerate(starts)): ONE}
    for z, row in enumerate(rows):
        next_states = Counter()
        for state, mass in states.items():
            active = tuple(t for i, t in state if i == z)
            if not active:
                next_states[state] += mass
                continue
            rest = tuple(x for x in state if x[0] != z)
            n = len(active)
            for m in range(1, n + 1):
                prob = death_prob(n, m, survival[z])
                assert prob >= 0
                if not prob:
                    continue
                for result, likelihood in merge_histories(active, m):
                    for dest, routing in assignments(row, m, rho):
                        next_states[rest + tuple(zip(dest, result))] += mass * prob * likelihood * routing
        states = next_states
        assert sum(states.values()) == 1
    hits = Counter()
    for state, mass in states.items():
        assert all(i == len(rows) for i, _ in state)
        for result, prob in merge_histories(tuple(t for _, t in state), 1):
            clades = {x & 15 for x in result[0][1] if (x & 15).bit_count() == 2}
            splits = {min(x, x ^ 15) for x in clades}
            assert len(splits) == 1
            hits[next(iter(splits))] += mass * prob
    assert sum(hits.values()) == 1
    return tuple(hits[x] for x in (3, 5, 6))


def signed_visits(sigma, a, b):
    def visit(i):
        while i < len(sigma):
            yield i
            i = sigma[i]
    first, second = set(visit(a)), set(visit(b))
    return tuple(int(z in first) - int(z in second) for z in range(len(sigma)))


def contrast(rows, survival, rho, a=0, b=1):
    """Square the conditional flow difference using two draws of the entire switching."""
    paths = {s: signed_visits(s, a, b) for s in product(*[dict(r) for r in rows])}
    coeff = [1 / x - 1 for x in survival]
    expected = F(0)
    for x, y in product(paths, repeat=2):
        mass = prod(routing_probability(row, (i, j), rho) for row, i, j in zip(rows, x, y))
        expected += mass * sum(c * i * j for c, i, j in zip(coeff, paths[x], paths[y]))
    assert expected >= 0
    if rho:
        same = all(not c or not val for vs in paths.values() for c, val in zip(coeff, vs))
        assert same == (expected == 0)
    return expected


def network_checks(rows, survival, rho, full=False, slices=False):
    root = len(rows)
    assert all(z < i <= root for z, row in enumerate(rows) for i, _ in row)
    raw = kernel(rows, survival, rho)
    reduced = kernel(rows, survival, rho, reduced=True)
    q = raw(0, 0, 1, 1)
    expected = contrast(rows, survival, rho)
    s = prod(survival)
    assert (q == THIRD) == (expected == 0)
    assert THIRD + 2 * THIRD * s * expected <= q <= 1 - 2 * THIRD * s
    assert raw(0, 1, 0, 1) == raw(0, 1, 1, 0) == (1 - q) / 2
    assert q == reduced(0, 0, 1, 1)
    if full:
        for start in [(0, 0, 1, 1), (0, 0, 1, 1, 0)]:
            assert full_genealogy(rows, survival, rho, start) == (q, (1 - q)/2, (1 - q)/2)
    if slices:
        positions = range(root + 1)
        for a, b in product(positions, repeat=2):
            mat = []
            for c in positions:
                line = []
                for d in positions:
                    p = raw(a, b, c, d)
                    assert p == reduced(a, b, c, d) == raw(c, d, a, b)
                    assert p + raw(a, c, b, d) + raw(a, d, b, c) == 1
                    assert s * THIRD <= p <= 1 - 2 * s * THIRD
                    line.append(p - s * THIRD)
                mat.append(line)
            assert_psd(mat)
    return q


@cache
def histories(n, k, slots):
    """Unnormalized count by number of surviving lineages, ordered merges with padding."""
    if not k:
        return Counter({n: 1})
    active = n*(n-1)
    result = Counter({i: c*(slots - active) for i, c in histories(n, k-1, slots).items()})
    if active:
        result.update({i: c*active for i, c in histories(n-1, k-1, slots).items()})
    assert sum(result.values()) == slots**k
    return result


def main():
    for n in range(1, 7):
        for k in range(10):
            slots = max(2, n*(n-1))
            for extra in (0, 1, 6, 17):
                counts = histories(n, k, slots + extra)
                for i in range(1, n+1):
                    assert counts[i] == sum(comb(k, j)*histories(n, j, slots)[i]*extra**(k-j)
                                            for j in range(k+1))
    half = ((2, F(1, 2)), (3, F(1, 2)))
    rows = (half, half, ((4, ONE),), ((4, ONE),))
    for rho in (F(0), F(1, 7), F(2, 3), ONE):
        for s in (ONE, F(3, 5), F(1, 8)):
            q = network_checks(rows, (ONE, ONE, s, ONE), rho, full=(s == F(3, 5)), slices=True)
            assert q == THIRD + (1-s)*rho*THIRD
    rng = Random(386086)
    for n in range(2, 8):
        for iteration in range(8):
            rows = []
            for i in range(n):
                candidates = list(range(i+1, n+1))
                if len(candidates) > 1 and rng.randrange(3):
                    a, b = rng.sample(candidates, 2)
                    p = F(rng.randrange(1, 5), 5)
                    rows.append(((a, p), (b, 1-p)))
                else:
                    rows.append(((rng.choice(candidates), ONE),))
            survival = tuple(rng.choice([ONE, F(2, 5), F(1, 2), F(3, 4)]) for _ in rows)
            rho = rng.choice([F(0), F(3, 8), ONE])
            network_checks(tuple(rows), survival, rho, full=(iteration == 0),
                           slices=(iteration == 1 and n < 6))
    print("PASS population paths, Dirichlet moments, full genealogies, pruning, "
          "switchings, slice bounds and clock padding")


if __name__ == "__main__":
    main()
