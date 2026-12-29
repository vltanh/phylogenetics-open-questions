#!/usr/bin/env python3
"""Exact hidden-ancestor checks on emitted strings and label ambiguity.

Each branch is enumerated as a conditional distribution on literal emitted
strings. Independence conditional on the hidden ancestor permits multiplying
the two conditional means; ancestral signs are then summed out. This avoids
enumerating a prohibitively large Cartesian product without invoking the
proposed moment formula anywhere in the raw sequence calculation.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import json

from verify import count_contrast


def conditional_site(x, p, rho, u):
    law = defaultdict(Q)
    for e, z, d, b in product((-1, 1), (-1, 1), (0, 1), (0, 1)):
        mass = (1 + rho * e) / 2 * Q(1, 2)
        mass *= p if d else 1 - p
        mass *= u if b else 1 - u
        chunk = ((z,) if b else ()) + ((x * e,) if d else ())
        law[chunk] += mass
    return {chunk: mass for chunk, mass in law.items() if mass}


def conditional_strings(x, p, rho, u):
    law = {(): Q(1)}
    for letter in x:
        expanded = defaultdict(Q)
        for prefix, pmass in law.items():
            for chunk, cmass in conditional_site(letter, p, rho, u).items():
                expanded[prefix + chunk] += pmass * cmass
        law = expanded
    assert sum(law.values()) == 1
    return law


def gap(m, d):
    endpoints = sum((d ** (j-i-1) for i in range(m) for j in range(i+1, m)), Q(0))
    grouped = sum(((m-1-g)*d**g for g in range(max(m-1, 0))), Q(0))
    assert endpoints == grouped
    return endpoints


def exact_case(m, branch1, branch2):
    c1 = c2 = Q(0)
    mean1 = mean2 = second1 = second2 = Q(0)
    records = 0
    for x in product((-1, 1), repeat=m):
        law1, law2 = (conditional_strings(x, *branch) for branch in (branch1, branch2))
        records += len(law1) + len(law2)
        one1 = sum(mass * count_contrast(y, 1) for y, mass in law1.items())
        one2 = sum(mass * count_contrast(y, 1) for y, mass in law2.items())
        two1 = sum(mass * count_contrast(y, 2) for y, mass in law1.items())
        two2 = sum(mass * count_contrast(y, 2) for y, mass in law2.items())
        c1 += one1 * one2 / 2**m
        c2 += two1 * two2 / 2**m
        mean1 += sum(mass * len(y) for y, mass in law1.items()) / 2**m
        mean2 += sum(mass * len(y) for y, mass in law2.items()) / 2**m
        second1 += sum(mass * len(y)**2 for y, mass in law1.items()) / 2**m
        second2 += sum(mass * len(y)**2 for y, mass in law2.items()) / 2**m
    p1, r1, u1 = branch1
    p2, r2, u2 = branch2
    a = p1*p2*r1*r2
    h = (1-u1)*(1-u2)
    d = h*(1-p1)*(1-p2)
    assert c1 == m*a, (m, branch1, branch2, c1)
    assert c2 == a*a*h*gap(m, d), (m, branch1, branch2, c2)
    for mean, second, (p, _, u) in ((mean1, second1, branch1), (mean2, second2, branch2)):
        assert mean == m*(p+u)
        assert second-mean**2 == m*(p*(1-p)+u*(1-u))
    return records


def unordered_roots(s, v):
    t = (v-s+s*s)/2
    discriminant = s*s-4*t
    assert discriminant >= 0
    n, d = isqrt(discriminant.numerator), isqrt(discriminant.denominator)
    assert n*n == discriminant.numerator and d*d == discriminant.denominator
    delta = Q(n, d)
    return ((s-delta)/2, (s+delta)/2)


def summarize(m, p1, u1, p2, u2, r):
    a = p1*p2*r
    h = (1-u1)*(1-u2)
    d = h*(1-p1)*(1-p2)
    return (a, a*a*h*gap(m, d), p1+u1, p1*(1-p1)+u1*(1-u1),
            p2+u2, p2*(1-p2)+u2*(1-u2))


def recover_candidates(m, summary):
    a, b, s1, v1, s2, v2 = summary
    assert m >= 2 and a > 0
    roots1, roots2 = unordered_roots(s1, v1), unordered_roots(s2, v2)
    d = (1-roots1[0])*(1-roots1[1])*(1-roots2[0])*(1-roots2[1])
    h = b/(a*a*gap(m, d))
    candidates = set()
    for (p1, u1), (p2, u2) in product((roots1, roots1[::-1]), (roots2, roots2[::-1])):
        if p1*p2 <= 0 or (1-u1)*(1-u2) != h:
            continue
        r = a/(p1*p2)
        if 0 < r <= 1:
            candidates.add((p1, u1, p2, u2, r))
    return candidates


def label_checks():
    cases = ambiguous = 0
    for p1, u1, p2, u2 in product((Q(1, 4), Q(1, 2), Q(3, 4), Q(1)), repeat=4):
        for r in (Q(1, 5), Q(1, 2), Q(1)):
            theta = (p1, u1, p2, u2, r)
            summary = summarize(4, *theta)
            found = recover_candidates(4, summary)
            assert theta in found
            assert len(found) <= 4
            for candidate in found:
                assert summarize(4, *candidate) == summary
            all_masks = set()
            for q1, v1 in ((p1, u1), (u1, p1)):
                for q2, v2 in ((p2, u2), (u2, p2)):
                    rr = summary[0]/(q1*q2)
                    if 0 < rr <= 1 and summarize(4, q1, v1, q2, v2, rr) == summary:
                        all_masks.add((q1, v1, q2, v2, rr))
            assert found == all_masks
            if max(p1, u1, p2, u2) < 1 and (1-u1)*(1-u2) != (1-p1)*(1-p2):
                assert found == {theta}
            ambiguous += len(found) > 1
            cases += 1
    theta = (Q(4, 5), Q(3, 5), Q(1, 5), Q(3, 5), Q(1))
    swapped = (Q(3, 5), Q(4, 5), Q(3, 5), Q(1, 5), Q(4, 9))
    for m in range(2, 9):
        assert summarize(m, *theta) == summarize(m, *swapped)
        assert recover_candidates(m, summarize(m, *theta)) == {theta, swapped}
    return cases, ambiguous


def rational_sqrt(value):
    numerator, denominator = isqrt(value.numerator), isqrt(value.denominator)
    assert numerator*numerator == value.numerator
    assert denominator*denominator == value.denominator
    return Q(numerator, denominator)


def star_case(m, branches):
    """Recover all nine branch parameters from actual leaf-only expectations."""
    pairs = ((0, 1), (0, 2), (1, 2))
    c1, c2 = {ij: Q(0) for ij in pairs}, {ij: Q(0) for ij in pairs}
    means, seconds = [Q(0)]*3, [Q(0)]*3
    records = 0
    for x in product((-1, 1), repeat=m):
        one, two = [], []
        for j, branch in enumerate(branches):
            law = conditional_strings(x, *branch)
            records += len(law)
            one.append(sum(mass*count_contrast(y, 1) for y, mass in law.items()))
            two.append(sum(mass*count_contrast(y, 2) for y, mass in law.items()))
            means[j] += sum(mass*len(y) for y, mass in law.items())/2**m
            seconds[j] += sum(mass*len(y)**2 for y, mass in law.items())/2**m
        for i, j in pairs:
            c1[i, j] += one[i]*one[j]/2**m
            c2[i, j] += two[i]*two[j]/2**m
    s = [value/m for value in means]
    v = [(seconds[j]-means[j]**2)/m for j in range(3)]
    branch_gaps = [1-s[j]+(v[j]-s[j]+s[j]**2)/2 for j in range(3)]
    amplitudes = {ij: c1[ij]/m for ij in pairs}
    H = {ij: c2[ij]/(amplitudes[ij]**2*gap(m, branch_gaps[ij[0]]*branch_gaps[ij[1]]))
         for ij in pairs}
    h0 = rational_sqrt(H[0, 1]*H[0, 2]/H[1, 2])
    recovered_h = (h0, H[0, 1]/h0, H[0, 2]/h0)
    recovered_u = [1-value for value in recovered_h]
    recovered_p = [s[j]-recovered_u[j] for j in range(3)]
    R = {(i, j): amplitudes[i, j]/(recovered_p[i]*recovered_p[j]) for i, j in pairs}
    r0 = rational_sqrt(R[0, 1]*R[0, 2]/R[1, 2])
    recovered_r = (r0, R[0, 1]/r0, R[0, 2]/r0)
    assert tuple(zip(recovered_p, recovered_r, recovered_u)) == tuple(branches)
    return records


def main():
    branches = [
        (Q(0), Q(1, 2), Q(0)), (Q(1), Q(1), Q(0)),
        (Q(1), Q(0), Q(1)), (Q(1, 2), Q(1, 3), Q(1, 2)),
        (Q(2, 3), Q(3, 4), Q(1, 4)), (Q(1, 3), Q(2, 3), Q(3, 4)),
        (Q(1, 2), Q(1), Q(1)), (Q(1), Q(1, 2), Q(1, 2)),
    ]
    cases = records = 0
    for m in (0, 1, 2, 3):
        for index, branch in enumerate(branches):
            for other in (branches[index], branches[(index+3) % len(branches)]):
                records += exact_case(m, branch, other)
                cases += 1
    for m in (4, 5):
        records += exact_case(m, branches[4], branches[5])
        cases += 1
    label_cases, ambiguous = label_checks()
    stars = (
        ((Q(4, 5), Q(2, 3), Q(3, 5)), (Q(1, 5), Q(3, 4), Q(3, 5)),
         (Q(3, 7), Q(4, 5), Q(2, 7))),
        ((Q(1), Q(1), Q(0)), (Q(2, 3), Q(1, 2), Q(1, 4)),
         (Q(1, 3), Q(2, 3), Q(3, 4))),
        ((Q(1, 2), Q(1, 2), Q(1, 2)),)*3,
    )
    star_records = sum(star_case(m, branches) for m in (2, 3, 4) for branches in stars)
    report = dict(two_leaf_channel_cases=cases, conditional_emitted_string_records=records,
                  label_parameter_cases=label_cases, ambiguous_label_cases=ambiguous,
                  rational_ambiguity_witness_lengths=7,
                  three_leaf_star_cases=9, star_conditional_emitted_string_records=star_records,
                  star_parameters_recovered_per_case=9,
                  arithmetic='fractions.Fraction; exact finite sums on emitted strings',
                  lean_verification_record="checks/build-repair-verification.json", result='PASS')
    print(json.dumps(report, indent=2))
    Path(__file__).with_name('two_leaf_results.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
