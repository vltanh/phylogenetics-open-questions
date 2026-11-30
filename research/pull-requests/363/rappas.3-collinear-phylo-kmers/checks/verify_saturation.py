#!/usr/bin/env python3
"""Exact checks of unconditional iid saturation and joint-risk certificates."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from tree_model import (DNA, X, Y, BUDGET, posterior, reference_mass, word_score,
                        joint_profile_likelihoods)


def coverage_probability(N):
    """Exact k=1 event DP on the four unanimous coupons plus all other columns."""
    atom = F(53, 2048)
    states = [F(0)] * 16
    states[0] = F(1)
    for _ in range(N):
        nxt = [F(0)] * 16
        for mask, mass in enumerate(states):
            nxt[mask] += mass * (1 - 4 * atom)
            for a in DNA:
                nxt[mask | (1 << a)] += mass * atom
        states = nxt
    assert sum(states) == 1
    return states[-1]


def main():
    cap = F(85, 106)
    single_p, single_q, envelope = [], [], []
    cap_checks = 0
    for c in product(DNA, repeat=3):
        mass = reference_mass(*c)
        for leaf in (False, True):
            for value in posterior(leaf, *c):
                assert value <= cap
                cap_checks += 1
        for a in DNA:
            p = mass * posterior(True, *c)[a]
            q = mass * posterior(True, c[1], c[0], c[2])[a]
            h = mass * BUDGET[a] if c in (X, Y) else (p + q) / 2
            assert p * q <= h * h
            assert joint_profile_likelihoods((c,), (a,)) == (p, q)
            assert joint_profile_likelihoods(((c[1], c[0], c[2]),), (a,)) == (q, p)
            single_p.append(p); single_q.append(q); envelope.append(h)
        assert sum(mass * x for x in posterior(True, *c)) == mass
        assert sum(mass * x for x in posterior(True, c[1], c[0], c[2])) == mass
    assert sum(single_p) == sum(single_q) == 1
    assert sum(envelope) == F(1023, 1024)
    for a in DNA:
        assert reference_mass(a, a, a) == F(53, 2048)
        assert posterior(False, a, a, a)[a] == cap

    compared = 0
    for k in (1, 2, 3):
        words = tuple(product(DNA, repeat=k))
        columns = tuple((a, a, a) for word in words for a in word) + (X,) * k
        for branch in (False, True):
            profiles = [tuple(posterior(leaf, c[1], c[0], c[2]) if branch
                              else posterior(leaf, *c) for c in columns)
                        for leaf in (False, True)]
            for word in words:
                score = max(word_score(rows[j:j+k], word)
                            for rows in profiles for j in range(len(rows) - k + 1))
                assert score == cap ** k
                compared += 1

    risks = {}
    for n in (1, 2):
        risk = sum((min(prod((single_p[i] for i in w), start=F(1)),
                        prod((single_q[i] for i in w), start=F(1)))
                    for w in product(range(256), repeat=n)), F(0)) / 2
        assert risk <= F(1023, 1024) ** n / 2
        risks[str(n)] = str(risk)

    covers = {}
    for N in (0, 1, 4, 12, 100, 200):
        cover = coverage_probability(N)
        failure = 4 * (1 - F(53, 2048)) ** N
        assert 1 - cover <= failure
        covers[str(N)] = {'coverage_decimal': float(cover), 'union_bound_decimal': float(failure)}
    assert 4 * (1 - F(53, 2048)) ** 200 + F(1023, 1024) ** 200 < 1

    # A saturated pair of references with different conditional query laws.
    # The decision depends on the last query base, so constant-tie arguments
    # alone do not explain the exact cancellation under reference-tip swapping.
    first = tuple((a, a, a) for a in DNA) + (X,)
    swapped = tuple((c[1], c[0], c[2]) for c in first)
    event_mass = 2 * prod((reference_mass(*c) for c in first), start=F(1))
    event_error = F(0)
    for columns in (first, swapped):
        for read in product(DNA, repeat=5):
            p, q = joint_profile_likelihoods(columns, read)
            decision = read[-1] == 0
            event_error += (q if decision else p) / 2
    assert event_error == event_mass / 2

    result = {
        'status': 'passed exact rational checks; no simulation or Lean compilation',
        'posterior_cap_checks': cap_checks,
        'site_envelope_checks': 256,
        'joint_site_swap_checks': 256,
        'query_dependent_swap_event_reads': 2048,
        'query_dependent_swap_event_error_ratio': str(event_error / event_mass),
        'site_envelope_sum': '1023/1024',
        'unanimous_column_probability': '53/2048',
        'complete_sliding_window_scores_compared': compared,
        'joint_bayes_errors': risks,
        'coverage_event_checks_k1': covers,
        'finite_separation_check': 'k=1,N=200: failureBound + (1023/1024)^200 < 1, exact',
        'scope': 'Finite source-specific certificates; bounds can be loose at practical lengths.',
    }
    (ROOT/'continuation/saturation_verification.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
