"""Independent exact tests for the population laws, switches and packet experiments."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

from spectral_decoder import decode_pair_ratios, rational, recover_spectrum


def decoder():
    for q in (Q(1, 4), Q(1, 2), Q(4, 5)):
        for r in (Q(0), Q(1, 3), Q(1)):
            left = q*q + r*q*(1-q)
            right = (1-q)**2 + r*q*(1-q)
            assert decode_pair_ratios(left, right) == (q, r)
    for width in range(1, 5):
        expected = [(Q(i, 7), Q(2*i + 1, 8)) for i in range(1, width + 1)]
        values = [sum(w*x**j for x, w in expected) for j in range(11)]
        assert recover_spectrum(values, 5) == expected
    for bad in ("x", "1 + 2", "sum([2])", 0.1, True):
        try:
            rational(bad)
        except ValueError:
            continue
        raise AssertionError(bad)


def profile():
    # Time is measured in units of log 2. Each record stores its starting mass.
    for p, rho, left, right in product((Q(1, 5), Q(1, 2)), (Q(0), Q(1, 2), Q(1)),
                                      (1, 2), (1, 3)):
        cut = Q(1, 2)
        cross = cut*p*(1-p)*(1-rho)
        u, v = cut*p-cross, cut*(1-p)-cross
        root = u/2**(2*left) + v/2**(2*right) + 2*cross
        records = [(1, 0, 1, Q(1)), (left, 1, 3, u), (right, 1, 3, v), (1, 3, None, root)]
        jumps = Counter()
        for rate, a, b, mass in records:
            amplitude = mass*rate*2**(rate*a)
            jumps[rate, a] += amplitude
            if b is not None:
                jumps[rate, b] -= amplitude
        for t, expected in [(0, 1), (1, -2*cross), (3, 2*cross)]:
            assert sum(c / (rate*2**(rate*time)) for (rate, time), c in jumps.items()
                       if time == t) == expected
        shifts = {r for r, *_ in records}
        nodes = {Q(1, 2**a) for _, a, *_ in records}
        sequence = []
        for k in range(len(shifts)*len(nodes)+7):
            val = sum(rate*mass*Q(1, 2**(k*a)) / (rate+k) *
                      (1 if b is None else 1-Q(1, 2**((rate+k)*(b-a))))
                      for rate, a, b, mass in records)
            assert val == sum(c * Q(1, 2**((r+k)*t)) / (r+k) for (r, t), c in jumps.items())
            if not k:
                assert val == 1
            sequence.append(val * prod(k+r for r in shifts))
        for node in nodes:
            for _ in shifts:
                sequence = [b-node*a for a, b in zip(sequence, sequence[1:])]
        assert sequence and not any(sequence)


def network(switched):
    ages = {k: v for v, k in enumerate("hHAXBUMNDKPQTR")}
    ages.update({i: 0 for i in "abc"})
    arcs = "RP RT Tc TQ Pa Qb PD QK DM DN KX KU MU NB XA UB AH BH Hh".split()
    arcs += ("MA NX" if switched else "MX NA").split()
    parents = {v: [u for u, w in arcs if w == v] for v in ages}
    children = {v: frozenset(w for u, w in arcs if u == v) for v in ages}
    assert all(ages[u] > ages[v] for u, v in arcs)
    for v in ages:
        degree = len(parents[v]), len(children[v])
        if not ages[v]:
            assert degree == (1, 0)
        elif v == "R":
            assert degree == (0, 2)
        else:
            assert degree in ((2, 1), (1, 2))
    assert switched != any(children[i] == children[j] and len(children[i]) == 2
                           for i, j in combinations(ages, 2))
    # Check biconnectivity directly by deleting each internal vertex in turn.
    internal = {v for v in ages if ages[v]}
    for excluded in internal:
        live = internal - {excluded}
        seen = {min(live)}
        while True:
            more = {u for v in seen for u in children[v].union(parents[v]) if u in live}
            if more <= seen:
                break
            seen.update(more)
        assert seen == live

    def paths(v):
        if v == "R":
            yield [v], Q(1)
        for u in parents[v]:
            p = Q(1, len(parents[v]))
            if v in "AB":
                p = Q(2 if u in "XU" else 1, 3)
            for route, weight in paths(u):
                yield [v] + route, p*weight

    out = []
    for route, weight in paths("h"):
        assert weight == Q(1, 6)
        out.append(tuple(u+v for u, v in zip(route, route[1:])
                         for _ in range(ages[u], ages[v])))
    assert len(set(out)) == 6
    return out


def site(route_triple, r, w):
    """Backward integration with exp(-k) = r and mutation discount w*k."""
    # pair[i] omits copy i. At the root all remaining blocks share a population.
    pair = [Q(1, 1+2*w)]*3
    triple = Q(1, (1+w)*(1+2*w))
    for positions in reversed(list(zip(*route_triple))):
        common = [positions[(i+1) % 3] == positions[(i+2) % 3] for i in range(3)]
        n = sum(common)
        first = n + 3*w
        triple *= r**first
        for i, allowed in enumerate(common):
            if allowed:
                second = 2*w + (n == 3)
                equilibrium = Q(n == 3, second)
                future = (pair[(i+1) % 3] + pair[(i+2) % 3])/2
                triple += (equilibrium * (1-r**first)/first +
                           (future-equilibrium) * (r**second-r**first)/(first-second))
        pair = [Q(e, 2*w+e)*(1-r**(2*w+e)) + r**(2*w+e)*pair[i] for i, e in enumerate(common)]
    return triple


def switched():
    a, b = network(False), network(True)

    def pair_law(paths):
        return Counter((x[9], y[9], tuple(i == j for i, j in zip(x, y)))
                       for x, y in product(paths, repeat=2))

    def survival(paths):
        return Counter(sum(i == j for st in list(zip(*triple))[:7] for i, j in combinations(st, 2))
                       for triple in product(paths, repeat=3))

    assert pair_law(a) == pair_law(b)
    assert survival(a) - survival(b) == Counter({4: 6, 6: 6})
    assert survival(b) - survival(a) == Counter({5: 12})
    for r, w in [(Q(1, 2), 1), (Q(2, 3), 1), (Q(3, 4), 2), (Q(1, 3), 3)]:
        x, y = (sum(site(t, r, w) for t in product(paths, repeat=3))/216 for paths in (a, b))
        z = r**w
        predicted = ((r*z)**3 * r*z**5*(1-z)*((1-r*z)*(z**6+z**7) - 2*(1-r)*z**24) /
                     (72*(1+w)*(1+2*w)))
        assert x-y == predicted > 0
        if (r, w) == (Q(1, 2), 1):
            assert x-y == Q(294911, 59373627899904)


def partitions(n):
    if n == 0:
        yield ()
    else:
        for part in partitions(n-1):
            for b in range(max(part, default=-1)+2):
                yield part + (b,)


def slopes(sizes, groups, rates):
    """Drop in total pair hazard on each prescribed merger."""
    load = Counter()
    for size, group in zip(sizes, groups):
        load[group] += size

    def total():
        return sum(comb(size, 2)*rates[g] for g, size in load.items())

    result = []
    for size, group in zip(sizes, groups):
        for _ in range(size-1):
            before = total()
            load[group] -= 1
            result.append(before-total())
    return tuple(result)


def packets():
    for n in range(1, 6):
        for sizes in product((3, 4), repeat=n):
            possible = list(partitions(n))
            vectors = Counter(slopes(sizes, p, [1]*n) for p in possible)
            for p in possible:
                if tuple(sorted(p)) != p:
                    continue
                masses = [sum(s for s, q in zip(sizes, p) if q == b) for b in range(max(p)+1)]
                if masses == sorted(masses):
                    assert vectors[slopes(sizes, p, [1]*n)] == 1
    # Send distinct lineages independently over a split with tied rates.
    # Compare matching slope mass to the sum over permitted placements.
    for n, m, marked in product(range(3, 6), range(3, 6), (False, True)):
        count = n+marked, m
        order = sorted((0, 1), key=count.__getitem__)
        sizes = [count[i] for i in order]
        desired = slopes(sizes, order, [1, 1])
        for p in (Q(1, 2), Q(1, 5), Q(3, 4)):
            mass = Q(0)
            for bits in product((0, 1), repeat=n+m):
                if len(set(bits[:n])) > 1 or len(set(bits[n:])) > 1:
                    continue
                if marked and bits[0] != 0:
                    continue
                groups = [bits[0], bits[n]]
                if slopes(sizes, [groups[i] for i in order], [1, 1]) == desired:
                    mass += p**bits.count(0)*(1-p)**bits.count(1)
            assert mass == p**n*(1-p)**m + (0 if marked else p**m*(1-p)**n)


if __name__ == "__main__":
    decoder()
    profile()
    switched()
    packets()
    print("PASS exact spectra, filters, route laws, site integrals and packet tests")
