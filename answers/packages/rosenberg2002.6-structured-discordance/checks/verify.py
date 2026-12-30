"""Exercise the concordance models and estimators using exact arithmetic."""

import json
from math import prod
from pathlib import Path

from fractions import Fraction as F
from itertools import combinations, product

from bounds import maximize, posterior_interval
from clocks import alias, attribution, calibration, clock, infer_triplet, triplet
from panels import adaptive, diagonal, panel, scalar_alias, spectrum
from discordance import (exposure_decay, exposure_interval, exposure_probabilities,
                         identified_interval, witness)


def laws(n, denominator):
    for indices in combinations(range(denominator+n-1), n-1):
        counts = tuple(y-x-1 for x, y in zip((-1, *indices), (*indices, denominator+n-1)))
        yield tuple(F(x, denominator) for x in counts)


def verify_robust():
    a = (F(2, 3), F(1, 6), F(1, 6))
    b = (F(1, 9), F(7, 9), F(1, 9))
    total = 0
    for p, r, e in product(laws(3, 5), (F(0), F(1, 5), F(1)), (F(0), F(1, 6), F(1, 3))):
        interval = identified_interval(p, a, b, r, e)
        rates = {F(j, 10) for j in range(11)}
        if interval:
            rates.update(interval)
        for g in rates:
            mandatory = tuple((1-r)*((1-g)*x+g*y) for x, y in zip(a,b))
            exact = max(sum(x-y for j, (x,y) in enumerate(zip(mandatory,p))
                            if mask & (1<<j)) for mask in range(8))
            assert (interval is not None and interval[0] <= g <= interval[1]) == (exact <= e)
            w = witness(p, a, b, r, g)
            assert tuple(sum(w[s][t][j] for s,t in product(range(3), repeat=2))
                         for j in range(3)) == p
            assert tuple(sum(sum(row) for row in origin) for origin in w) == (
                (1-r)*(1-g), (1-r)*g, r)
            assert sum(w[s][i][j] for s,i,j in product(range(3), repeat=3) if i != j) == exact
            total += 1
    return total


def verify_exposures():
    a = (F(2, 3), F(1, 6), F(1, 6))
    b = (F(1, 9), F(7, 9), F(1, 9))
    c = (F(1, 5), F(1, 2), F(3, 10))
    noise = [(F(2,3), F(1,6), F(1,6)), (F(1,5), F(3,5), F(1,5)), (F(1,4), F(1,4), F(1,2))]
    tests = 0
    for p,z in product((F(0), F(1,4), F(3,4)), (F(1,5), F(1,2), F(9,10))):
        raw = exposure_probabilities(a,b,c,p,z,6)
        obs = [tuple(sum(d*row[i] for d,row in zip(law,noise)) for i in range(3))
               for law in raw]
        assert exposure_decay(obs) == z
        first = [law[0] for law in obs[:3]]
        h = F(1, 10000)
        for perturb in product((-h, F(0), h), repeat=3):
            lo, hi = exposure_interval([x+y for x,y in zip(first,perturb)], h)
            assert lo <= z <= hi
            tests += 1
    p, z, new_z = F(1, 3), F(1, 2), F(5, 9)
    old = exposure_probabilities(a,b,c,p,z,3)
    new_p = 1-(1-p)*(1-z)/(1-new_z)
    new_c = tuple((x-(1-new_p)*y)/new_p for x,y in zip(old[0],a))
    assert min(new_c) > 0 and sum(new_c)==1
    new = exposure_probabilities(a,b,new_c,new_p,new_z,3)
    assert old[:2] == new[:2] and old[2] != new[2]
    return tests


def require_rejection(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError("invalid input passed")


def explicit_history(c, a, b, s, rho, nu, q):
    """Enumerate coalescence, copy, mutation and exchange flags before conditioning."""
    rates = [[F(0)]*8 for _ in range(8)]
    calls = []
    for state in range(8):
        seen, kind = divmod(state, 4)
        if kind < 2:
            rates[state][4 + 1 - kind] = (a, b)[kind]
            rates[state][state + 2] = c
        trees = range(3) if kind < 2 else (kind - 2,)
        # For a clean copy an informative site marks the true pair.
        # A constant site gives a uniform random tie break.
        row = [rho*q, rho*(1-q), F(0), F(0), F(0)]
        for tree in trees:
            for informative, pr in enumerate((1-nu, nu)):
                y_values = (tree,) if informative else range(3)
                for y in y_values:
                    cause = 0 if y == 0 else 2 if seen else 3 if tree else 4
                    row[cause] += (1-rho)*pr/(len(trees)*len(y_values))
        calls.append(row)
    return clock(rates, [1]+[0]*7, calls, s)


def verify_clock():
    grid = (F(1, 3), F(1), F(2), F(5, 2), F(4), F(9))
    flags = regular = 0
    for c, a, b in ((1, 1, 1), (F(4, 3), F(1, 5), 0), (2, 2, 1), (2, 0, 1)):
        for rho, nu, q in ((F(0), F(1), F(0)), (F(1, 4), F(2, 3), F(1, 2)),
                           (F(1, 3), F(0), F(2, 5)), (F(1), F(1), F(1))):
            u, v = (1-rho)/3 + rho*q, (1-rho)*nu
            theta = c, a, b, u, v
            lo, hi = calibration(u, v)
            assert lo <= rho <= hi
            frequencies = []
            for s in grid:
                raw = explicit_history(c, a, b, s, rho, nu, q)
                p = triplet(theta, s)
                frequencies.append(p)
                assert raw[0] == p
                if p < 1:
                    assert attribution(theta, s, rho) == tuple(x/(1-p) for x in raw[1:])
                    mid = attribution(theta, s, (lo+hi)/2)
                    assert mid == tuple((x+y)/2 for x, y in zip(
                        attribution(theta, s, lo), attribution(theta, s, hi)))
                else:
                    require_rejection(lambda: attribution(theta, s, rho))
                flags += 1
            if a and v and a != 2*b:
                assert infer_triplet(grid, frequencies) == theta
                regular += 1
            else:
                require_rejection(lambda: infer_triplet(grid, frequencies))
                alt = ((c+3*b, 0, 0, u, c*v/(c+3*b)) if a and a == 2*b
                       else (c, a, b+1, u, v))
                assert [triplet(alt, s) for s in grid] == frequencies
    for sample in (*combinations(grid, 4), (F(1),)*4):
        left, right = alias(sample)
        assert right[1] < left[1] and left[2] < right[2]
        for fitted in left, right:
            c, a, b, u, v = fitted
            lo, hi = calibration(u, v)
            assert 0 < a < 2*b and 0 < v and lo <= F(1, 4) <= hi
        for s in grid:
            assert (triplet(left, s) == triplet(right, s)) == (s in sample)
    # Inserting self events has no effect on the observed law.
    args = ((F(2, 5), F(3, 5)), ((1, 0), (0, 1)), F(7))
    assert clock(((0, 1), (3, 0)), *args) == clock(((10, 1), (3, 9)), *args)
    require_rejection(lambda: clock(((0, -1), (0, 0)), *args))
    require_rejection(lambda: infer_triplet(grid[:4], [F(1, 3)]*4))
    theta = (1, 1, 1, F(1, 3), F(1, 2))
    p = [triplet(theta, i) for i in range(1, 7)]
    require_rejection(lambda: infer_triplet(range(1, 7), [*p[:-1], p[-1] + F(1, 100)]))
    return {"expanded_histories": flags, "regular_fits": regular,
            "frequencies": list(map(str, p)),
            "priority_posterior": list(map(str, attribution(theta, 1, F(1, 4))))}


def verify_posterior():
    a = F(3, 4), F(1, 4)
    b = a[::-1]
    q = F(1, 2), F(1, 2)
    r, e = F(1, 8), F(1, 10)
    score = lambda z, t, y: z == 1
    exact = posterior_interval(a, b, q, q, r, e, [1], score)
    assert [v for v, _ in exact] == [F(27, 160), F(1)]
    tested = 0
    for h, g in product((F(0), F(1, 20)), (None, F(0), F(1, 2), F(1), F(1, 10))):
        lower, upper = tuple(x-h for x in q), tuple(x+h for x in q)
        ends = posterior_interval(a, b, lower, upper, r, e, [1], score, g)
        fraction = identified_interval(q, a, b, r, e+h)
        assert (ends is None) == (g is not None and not fraction[0] <= g <= fraction[1])
        if ends is None:
            continue
        assert ends[0][0] <= ends[1][0]
        if g is None:
            assert ends[0][0] <= exact[0][0] <= exact[1][0] <= ends[1][0]
        for value, joint in ends:
            def mass(test):
                return sum(x for k, x in joint.items() if test(*k))

            assert min(joint.values()) >= 0 and sum(joint.values()) == 1
            for z, dist in enumerate((a, b)):
                base = mass(lambda i, t, y: z == i)
                assert all(mass(lambda i, t, y: z == i and t == j) == weight*base
                           for j, weight in enumerate(dist))
            wrong = mass(lambda i, t, y: i == 2)
            assert wrong <= r and mass(lambda i, t, y: t != y) <= e
            assert g is None or mass(score) == g*(1-wrong)
            p = mass(lambda i, t, y: y == 1)
            assert lower[1] <= p <= upper[1]
            assert mass(lambda i, t, y: y == 1 and score(i, t, y)) == value*p
            tested += 1
    assert posterior_interval(a, a, q, q, 0, 0, [1], score) is None
    assert maximize([1], [([1], 1), ([2], 2)]) == (1, (1,))
    assert maximize([1], [([1], -1)]) is None
    return {"endpoints": tested, "exchange": [str(v) for v, _ in exact]}


def verify_panels():
    total = 0
    for d in range(4):
        x = tuple((F(1, 2**(i+1)), F(1, 3**i)) for i in range(d))
        z = tuple(row[0] for row in x)
        for j in range(d+1):
            # Only masks containing all members of a designated slot set matter.
            f = tuple(F(1 + int((k & (2**j-1)) == 2**j-1), 3) for k in range(2**d))
            weights = spectrum(x, f, 2)
            for n in product(range(5), repeat=2):
                expected = sum(w*prod(z**k for z, k in zip(u, n)) for u, w in weights.items())
                assert panel(x, f, n) == expected
                total += 1
            queries = []

            def query(n):
                queries.append(n)
                return panel(diagonal(z), f, n)

            recovered, table = adaptive(d, query)
            assert recovered == z[:j] + (None,)*(d-j)
            assert len(queries) == 2**d+j and table == f
    # Equal node products can merge distinct responses.
    x = ((F(1, 2),), (F(1, 3),))
    y = ((F(1, 6),),)
    assert spectrum(x, (0, 0, 0, 1), 1) == spectrum(y, (0, 1), 1)
    for z, w in (((), ()), ((F(1, 2), F(1, 2)), (F(1, 4),)),
                 ((F(1, 2), F(1, 4), F(1, 16)), (F(1, 3), F(1, 9), F(1, 81)))):
        f, g, size = scalar_alias(z, w)
        assert min(f+g) > 0 and max(f+g) < 1
        for n in range(size):
            left = panel(tuple((t,) for t in z), f, (n,))
            right = panel(tuple((t,) for t in w), g, (n,))
            assert (left == right) == (n < size-1)
    return total


def run():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    require_rejection(lambda: exposure_decay(((1, 0), (F(2, 5), F(3, 5)),
                                              (F(1, 10), F(9, 10)))))
    require_rejection(lambda: exposure_decay(((1, 0), (1, 0), (0, 1))))
    require_rejection(lambda: exposure_decay(((1, 0), (1, 0), (1,))))
    require_rejection(lambda: witness((1, 0), (1,), (1, 0), 0, 0))
    assert exposure_decay(((1, 0),)*3) is None
    return {"couplings": verify_robust(), "exposure_bands": verify_exposures(),
            "clock": verify_clock(), "posterior": verify_posterior(), "moments": verify_panels()}


if __name__ == "__main__":
    results = run()
    assert results == json.loads(Path(__file__).with_name("results.json").read_text())
    print("PASS exact concordance, attribution, identification and alias checks")
