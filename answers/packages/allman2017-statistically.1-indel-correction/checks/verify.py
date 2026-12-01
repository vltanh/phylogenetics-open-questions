#!/usr/bin/env python3
"""Exact rational checks on actual emitted strings; no external dependencies.

The enumeration is independent of the Lean moment formulas: it enumerates the
per-site channel, concatenates chunks, counts every observed overlapping word,
and only then compares expectations with the proposed closed forms.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path


def count_contrast(sequence, k):
    counts = Counter(tuple(sequence[i:i + k]) for i in range(len(sequence) - k + 1))
    return sum(count * prod(word) for word, count in counts.items())


def prod(xs):
    value = 1
    for x in xs:
        value *= x
    return value


def site_law(p, rho, u):
    law = defaultdict(Q)
    for x, e, z, d, b in product((-1, 1), (-1, 1), (-1, 1), (0, 1), (0, 1)):
        weight = Q(1, 2) * (1 + rho * e) / 2 * Q(1, 2)
        weight *= p if d else 1 - p
        weight *= u if b else 1 - u
        chunk = ((z,) if b else ()) + ((x * e,) if d else ())
        law[(x, chunk)] += weight
    law = {outcome: probability for outcome, probability in law.items() if probability}
    assert sum(law.values()) == 1
    assert all(probability > 0 for probability in law.values())
    return law


def enumerate_channel(m, p, rho, u):
    local = tuple(site_law(p, rho, u).items())
    e1 = e2 = length = total = Q(0)
    outcomes = 0
    for sites in product(local, repeat=m):
        x = tuple(site[0][0] for site in sites)
        y = tuple(letter for site in sites for letter in site[0][1])
        probability = prod(site[1] for site in sites)
        total += probability
        length += probability * len(y)
        e1 += probability * count_contrast(x, 1) * count_contrast(y, 1)
        e2 += probability * count_contrast(x, 2) * count_contrast(y, 2)
        outcomes += 1
    assert total == 1
    assert e1 == m * p * rho, (m, p, rho, u, e1)
    assert e2 == max(m - 1, 0) * (p * rho) ** 2 * (1 - u), (m, p, rho, u, e2)
    assert length == m * (p + u)
    return outcomes


def verify_slots(m):
    """Compare actual concatenated strings against adjacency-weighted words."""
    cases = 0
    for d in product((0, 1), repeat=m):
        for b in product((0, 1), repeat=m):
            active = tuple(j for j in range(2 * m) if (d[j // 2] if j % 2 else b[j // 2]))
            pairs = tuple(zip(active, active[1:]))
            for i in range(m - 1):
                assert ((2*i+1, 2*i+3) in pairs) == bool(d[i] and d[i+1] and not b[i+1])
            for x in product((-1, 1), repeat=m):
                for e in product((-1, 1), repeat=m):
                    for z in product((-1, 1), repeat=m):
                        letters = tuple(letter for i in range(m) for letter in (z[i], x[i] * e[i]))
                        y = tuple(letters[j] for j in active)
                        one = sum(letters[j] for j in active)
                        two = sum(letters[j] * letters[k] for j, k in pairs)
                        assert one == count_contrast(y, 1)
                        assert two == count_contrast(y, 2)
                        cases += 1
    return cases


def recover(a, b, r):
    if a <= 0:
        raise ValueError('Positive first cross-moment is required.')
    h = b / a**2
    p = r - 1 + h
    if not (0 <= h <= 1 and a <= p <= 1):
        raise ValueError('Moments are outside the Bernoulli-channel feasible region.')
    return p, a / p, 1 - h


def verify_inverse():
    cases = 0
    grid = tuple(Q(i, 12) for i in range(1, 13))
    for p, rho in product(grid, repeat=2):
        for u in (Q(i, 12) for i in range(13)):
            a, b, r = p*rho, (p*rho)**2*(1-u), p+u
            assert recover(a, b, r) == (p, rho, u)
            cases += 1
    feasible = infeasible = 0
    for a, b, r in product((Q(i, 8) for i in range(1, 9)),
                           (Q(i, 16) for i in range(17)),
                           (Q(i, 8) for i in range(17))):
        h, p = b/a**2, r-1+b/a**2
        inside = 0 <= b <= a**2 and a <= p <= 1
        try:
            pp, rr, uu = recover(a, b, r)
        except ValueError:
            assert not inside
            infeasible += 1
        else:
            assert inside and pp*rr == a and (pp*rr)**2*(1-uu) == b and pp+uu == r
            feasible += 1
    return cases, feasible, infeasible


def main():
    channel_cases = outcomes = 0
    for m in (1, 2, 3):
        for p, rho, u in product((Q(0), Q(1, 2), Q(1)),
                                 (Q(0), Q(1, 3), Q(1)),
                                 (Q(0), Q(1, 2), Q(1))):
            outcomes += enumerate_channel(m, p, rho, u)
            channel_cases += 1
    outcomes += enumerate_channel(4, Q(2, 3), Q(1, 3), Q(1, 4))
    channel_cases += 1
    slot_cases = sum(verify_slots(m) for m in range(4))
    inverse, feasible, infeasible = verify_inverse()
    # The sign projection of a four-state symmetric channel has mean rho.
    dna_projection = 0
    for rho in (Q(0), Q(1, 3), Q(1)):
        for x in range(4):
            sign_x = 1 if x < 2 else -1
            expectation = sum((rho*(x == y)+(1-rho)/4) * sign_x * (1 if y < 2 else -1)
                              for y in range(4))
            assert expectation == rho
            dna_projection += 1
    report = dict(channel_parameter_cases=channel_cases,
                  exactly_weighted_emitted_string_outcomes=outcomes,
                  slot_string_identities=slot_cases,
                  inverse_parameter_triples=inverse,
                  feasible_observation_triples=feasible,
                  rejected_observation_triples=infeasible,
                  symmetric_DNA_projection_cases=dna_projection,
                  arithmetic='fractions.Fraction; all comparisons exact',
                  lean_verification_record="checks/build-repair-verification.json",
                  result='PASS')
    print(json.dumps(report, indent=2))
    Path(__file__).with_name('results.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
