#!/usr/bin/env python3
"""Exact independent checks for the clock-triple proof. Standard library only."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json


def factors(q, a, b):
    return (
        1 + (q - 1) * (a*a + 2*a*b) + (q - 1)*(q - 2)*a*a*b,
        1 + (q - 1)*a*a - 2*a*b - (q - 2)*a*a*b,
        1 - a*a + (q - 2)*a*b - (q - 2)*a*a*b,
        1 - a*a - 2*a*b + 2*a*a*b,
    )


def transition(q, fidelity, parent, child):
    return (1 - fidelity) / q + (fidelity if parent == child else 0)


def markov(q, a, b, pattern):
    i, j, k = pattern
    return sum(transition(q, a, h, i) * transition(q, a, h, j)
               * transition(q, b, h, k) for h in range(q)) / q


def category(x):
    i, j, k = x
    if i == j == k:
        return 0
    if i == j:
        return 1
    if i == k:
        return 2
    if j == k:
        return 3
    return 4


def likelihood(q, n, cherry, a, b):
    aa, bb, cc, dd = factors(q, a, b)
    ns = n[cherry + 1]
    no = sum(n[1:4]) - ns
    return aa ** n[0] * bb ** ns * cc ** no * dd ** n[4]


def certificate(q, n):
    """Return a proved unique ML cherry, or None when this criterion is inconclusive."""
    assert q >= 2 and len(n) == 5 and all(isinstance(k, int) and k >= 0 for k in n)
    assert q != 2 or n[4] == 0
    maximum = max(n[1:4])
    winners = [j for j in range(3) if n[j + 1] == maximum]
    if len(winners) != 1 or q * (n[0] + maximum) <= sum(n):
        return None
    return winners[0]


def alignment_certificate(q, sequences):
    """Linear-time three-sequence certificate; symbols must come from a q-state alphabet."""
    assert len(sequences) == 3 and len({len(x) for x in sequences}) == 1
    assert len(set().union(*(set(x) for x in sequences))) <= q
    counts = [0] * 5
    for pattern in zip(*sequences):
        counts[category(pattern)] += 1
    return {"counts": counts, "cherry": certificate(q, counts)}


def main():
    totals = {"exact_hidden_state_probabilities": 0, "normalizations": 0,
              "certified_count_vectors": 0, "resolved_comparisons": 0,
              "star_improvement_witnesses": 0, "boundary_checks": 0}
    # The model is evaluated by summing over the actual hidden state, independently
    # of the four polynomial formulas used in the Lean development.
    for q in range(2, 8):
        for ai in range(6):
            a = F(ai, 5)
            for bi in range(ai + 1):
                b = F(bi, 5)
                aa, bb, cc, dd = factors(q, a, b)
                probs = [aa, bb, cc, cc, dd]
                total = F(0)
                pair = [F(0)] * 3
                for pattern in product(range(q), repeat=3):
                    p = markov(q, a, b, pattern)
                    assert p == probs[category(pattern)] / q**3
                    assert p >= 0
                    total += p
                    for z, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
                        pair[z] += p * (pattern[i] == pattern[j])
                    totals["exact_hidden_state_probabilities"] += 1
                assert total == 1
                assert pair == [(1 + (q - 1)*a*a)/q,
                                (1 + (q - 1)*a*b)/q,
                                (1 + (q - 1)*a*b)/q]
                assert bb - cc == q*a*(a-b)
                assert cc == (1-a)*(1+a+(q-2)*a*b)
                assert dd == (1-a)*(1+a-2*a*b)
                totals["normalizations"] += 1
    # Every count vector in this box satisfying the actual two hypotheses.
    for q in range(2, 7):
        for n in product(range(4), repeat=5):
            if q == 2 and n[4]:
                continue
            if certificate(q, n) != 0:
                continue
            totals["certified_count_vectors"] += 1
            for ai in range(1, 5):
                a = F(ai, 5)
                for bi in range(ai):
                    b = F(bi, 5)
                    good = likelihood(q, n, 0, a, b)
                    for wrong in (1, 2):
                        assert likelihood(q, n, wrong, a, b) < good
                        totals["resolved_comparisons"] += 1
            for s in (F(0), F(1, 5), F(1, 2), F(4, 5)):
                old = likelihood(q, n, 0, s, s)
                found = False
                for k in range(1, 65):
                    if s == 0:
                        a, b = F(1, 2**k), F(0)
                    else:
                        h = min(s/3, (1-s)/2) / 2**k
                        a, b = s+h, s-2*h
                    assert 0 <= b < a < 1
                    if likelihood(q, n, 0, a, b) > old:
                        found = True
                        break
                assert found, (q, n, s)
                totals["star_improvement_witnesses"] += 1
            for b in (F(0), F(1, 3), F(1)):
                assert likelihood(q, n, 1, F(1), b) == 0
                assert likelihood(q, n, 2, F(1), b) == 0
                totals["boundary_checks"] += 2
            assert all(likelihood(q, n, c, F(1), F(1)) == 0 for c in range(3))
            totals["boundary_checks"] += 3
    # A sparse alignment exercises the formerly unnecessary positive-count assumption.
    assert alignment_certificate(4, ["AAAA", "AAAA", "CCCC"])["cherry"] == 0
    assert certificate(4, [0, 2, 1, 1, 8]) is None  # guard fails: no claim
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(totals, indent=2) + "\n")
    print(json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
