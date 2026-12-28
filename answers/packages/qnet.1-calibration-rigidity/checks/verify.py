#!/usr/bin/env python3
"""Check circular incidences, distance extraction and independent-site calculations."""
from fractions import Fraction as F
from itertools import combinations, product
import json


def splits(n):
    # 0 is always in the complement, so each bipartition occurs exactly once.
    return tuple(frozenset(i for i in range(n) if mask >> i & 1)
                 for mask in range(0, 1 << n, 2)
                 if 2 <= mask.bit_count() <= n - 2
                 and sum(bool(mask >> i & 1) != bool(mask >> ((i + 1) % n) & 1)
                         for i in range(n)) == 2)


def canon(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def quartets(n):
    return tuple(q for a, b, c, d in combinations(range(n), 4)
                 for q in (canon(a, b, c, d), canon(a, c, b, d), canon(a, d, b, c)))


def displays(s, q):
    a, b = q
    return (set(a) <= s and not (set(b) & s)) or (set(b) <= s and not (set(a) & s))


def corner(s, n):
    a, b = min(s), max(s)
    return canon(a, b, a - 1, (b + 1) % n)


def incidence(n):
    ss = splits(n)
    qq = quartets(n)
    support = {q: tuple(i for i, s in enumerate(ss) if displays(s, q)) for q in qq}
    return ss, qq, support


def profile(weights, support):
    return {q: sum((weights[i] for i in ii), F(0)) for q, ii in support.items()}


def certify_profile(n, observations):
    """Return unique nonnegative split weights or a corner-based obstruction.

    observations maps canonical quartet pairs to exact nonnegative numbers.
    The fixed taxon order is 0,1,...,n-1.  A certificate is a row whose predicted
    value differs from the observed value. Private rows force every candidate
    to have the returned split coefficients.
    """
    ss, qq, supp = incidence(n)
    if set(observations) != set(qq):
        raise ValueError("one value for each resolved quartet is required")
    if any(x < 0 for x in observations.values()):
        raise ValueError("weights must be nonnegative")
    coefficients = tuple(F(observations[corner(s, n)]) for s in ss)
    rebuilt = profile(coefficients, supp)
    witness = next((q for q in qq if rebuilt[q] != observations[q]), None)
    return coefficients, witness


def estimator_tests():
    from math import comb, factorial, log
    from pathlib import Path
    from weights import estimate, pair_score, split_weight, weight
    example = json.loads(Path(__file__).with_name('example.json').read_text())
    result = estimate(example)
    assert [F(x['weight']) for x in result['quartets']] == [F(44,81), 0, 0]
    assert [F(x['weight']) for x in result['splits']] == [F(44,81), 0]
    for n in range(4, 9):
        ss, qq, supp = incidence(n)
        w = {s: F((7*i+4) % 11, 13) for i,s in enumerate(ss)}
        d = {(i,j): F(i+j+1, 3) + sum(v for s,v in w.items() if (i in s) != (j in s))
             for i,j in combinations(range(n), 2)}
        e = F(1, 17)
        disturbed = {(i,j): x + (-1)**(i+j)*e for (i,j),x in d.items()}
        for (a,b),(c,h) in qq:
            target = sum(v for s,v in w.items() if displays(s, ((a,b),(c,h))))
            assert weight(d,a,b,c,h) == target
            assert abs(weight(disturbed,a,b,c,h)-target) <= 2*e
        for size in range(2,n-1):
            for side in combinations(range(1,n),size):
                rest = sorted(set(range(n))-set(side))
                target = w.get(frozenset(side),0)
                assert split_weight(d,side,rest) == target
                assert abs(split_weight(disturbed,side,rest)-target) <= 2*e
    # Integrate over the exact conditional mismatch pattern distribution.
    for m in range(1,5):
        q, block = F(1,2), 3
        length = block*m
        for z in [F(0), F(2,5), q]:
            p = z * F(3,4)
            mass = mean = square = 0
            for pattern in product('AC', repeat=length):
                n = pattern.count('C')
                probability = p**n*(1-p)**(length-n)
                value = pair_score('A'*length, pattern, block, m)
                mass += probability
                mean += probability*value
                square += probability*value**2
            assert mass == 1 and mean == sum(z**k/k for k in range(1,m+1))
            assert abs(mean + log(1-z)) <= q**(m+1)/(1-q)
            assert square <= log(1-float(q)**0.5)**2
    # Direct finite JC edge probabilities with a positive baseline length.
    for m in range(1,9):
        n = m+1
        grid = range(n+1)
        h = F(1,2*n)
        coeff = [(-1)**(n-k)*comb(n,k) for k in grid]
        assert sum(max(0,x) for x in coeff) == 2**m
        for j in range(n):
            assert sum(coeff[k]*k**j for k in grid) == 0
        for j in range(m+1):
            def alignment(k):
                survival = F(9,10)*(1-h*k)
                return ((1+3*survival)/4)**j*((1-survival)/4)**(m-j)
            assert sum(coeff[k]*alignment(k) for k in grid) == 0
        gap = sum(-coeff[k]*log(1-h*k) for k in grid)
        assert gap >= h**n*factorial(m)
    x, y = F(1,4), F(3,4)
    assert (x*x+y*y)/2 > ((x+y)/2)**2


def main():
    estimator_tests()
    counts = dict(split_census=0, private_rows=0, incidence_entries=0,
                  overlap_paths=0, exact_profiles=0, nonlinear_failures=0,
                  diagonal_assignments=0, weighted_loss_pairs=0)
    examples = []
    for n in range(4, 16):
        ss, qq, supp = incidence(n)
        assert len(ss) == n * (n - 3) // 2
        counts['split_census'] += len(ss)
        counts['incidence_entries'] += len(ss) * len(qq)
        for i, s in enumerate(ss):
            assert supp[corner(s, n)] == (i,)
            counts['private_rows'] += 1
        if n == 4:
            assert all(len(ii) <= 1 for ii in supp.values())
        else:
            base = frozenset((1, 2))
            for s in ss:
                a, b = min(s), max(s)
                if a != 2:
                    q = canon(1, 2, 0, b + 1) if a == 1 else canon(1, 2, a, b)
                    assert displays(s, q) and displays(base, q)
                elif b < n - 1:
                    middle = frozenset(range(1, n - 1))
                    q = canon(2, b, 0, n - 1)
                    r = canon(1, 2, 0, n - 1)
                    assert all((displays(s, q), displays(middle, q),
                                displays(middle, r), displays(base, r)))
                else:
                    middle = frozenset((3, 4))
                    q = canon(3, 4, 0, 1)
                    r = canon(1, 2, 3, 4)
                    assert all((displays(s, q), displays(middle, q),
                                displays(middle, r), displays(base, r)))
                counts['overlap_paths'] += 1
        for k in range(3):
            w = tuple(F((i * 3 + k) % 7, k + 1) for i in range(len(ss)))
            y = profile(w, supp)
            got, witness = certify_profile(n, y)
            assert got == w and witness is None
            scaled = {q: F(3, 2) * x for q, x in y.items()}
            got, witness = certify_profile(n, scaled)
            assert witness is None and got == tuple(F(3, 2) * x for x in w)
            counts['exact_profiles'] += 2
        if n >= 5:
            base = ss.index(frozenset((1, 2)))
            wrap = ss.index(frozenset(range(1, n - 1)))
            w = [F(0)] * len(ss)
            w[base] = w[wrap] = F(1)
            y = profile(w, supp)
            for name, f in [('square', lambda x: x*x),
                            ('saturation', lambda x: x/(1+x))]:
                z = {q: f(x) for q, x in y.items()}
                got, witness = certify_profile(n, z)
                assert witness is not None
                shared = canon(1, 2, 0, n - 1)
                prediction = profile(got, supp)[shared]
                assert prediction == 2*f(F(1)) and z[shared] == f(F(2))
                assert prediction != z[shared]
                counts['nonlinear_failures'] += 1
                if n == 5:
                    examples.append(dict(transform=name, quartet=shared,
                                         observed=str(z[shared]), forced=str(prediction)))
    # Exhaust every binary diagonal calibration on all ten active five-taxon rows.
    ss, qq, supp = incidence(5)
    active = [q for q in qq if supp[q]]
    assert len(active) == 10
    accepted = 0
    for bits in product((F(0), F(1)), repeat=len(active)):
        d = dict(zip(active, bits))
        preserves_basis = True
        for j in range(len(ss)):
            y = {q: d.get(q, F(0)) * int(j in ii) for q, ii in supp.items()}
            if certify_profile(5, y)[1] is not None:
                preserves_basis = False
                break
        assert preserves_basis == (len(set(bits)) == 1)
        accepted += preserves_basis
        counts['diagonal_assignments'] += 1
    assert accepted == 2
    # At four taxa the same nonlinear functions preserve every tested profile.
    ss4, qq4, supp4 = incidence(4)
    for w in product(map(F, range(4)), repeat=len(ss4)):
        y = profile(w, supp4)
        for f in (lambda x: x*x, lambda x: x/(1+x), lambda x: F(0)):
            assert certify_profile(4, {q: f(x) for q, x in y.items()})[1] is None
            counts['exact_profiles'] += 1
    # Positive weights only on private corners suffice for identification.
    u = tuple(F(i % 3) for i in range(len(ss)))
    y = profile(u, supp)
    corners = {corner(s, 5) for s in ss}
    beta = {q: F(1 + i % 3) if q in corners else F(0)
            for i, q in enumerate(qq)}
    for w in product(map(F, range(3)), repeat=len(ss)):
        z = profile(w, supp)
        loss = sum(beta[q] * (z[q] - y[q])**2 for q in qq)
        assert (loss == 0) == (w == u)
        counts['weighted_loss_pairs'] += 1
    print(json.dumps(dict(status='PASS', counts=counts,
                         binary_diagonal_calibrations_preserving=accepted,
                         exact_nonlinear_obstructions=examples), indent=2))


if __name__ == '__main__':
    main()
