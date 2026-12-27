#!/usr/bin/env python3
"""Exact generator, history and isolated alignment calculations."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
import json
from pathlib import Path
from solver import unit_rates, cycle_rates, add_cycle, certificate, forward, raw_history_weight


def rank(matrix):
    a = [[F(x) for x in row] for row in matrix]
    if not a:
        return 0
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        scale = a[r][col]
        a[r] = [x/scale for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][col]:
                scale = a[i][col]
                a[i] = [x-scale*y for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def balance_matrix(n):
    edges = [(s, i) for s in range(1 << n) for i in range(n) if s & (1 << i)]
    matrix = []
    for s in range(1 << n):
        matrix.append([int(a == s) for a, i in edges])
        matrix.append([int((a ^ (1 << i)) == s) for a, i in edges])
    return edges, matrix


def deletion_choices(word, e, opposite=True):
    """Apply allowed deletions directly to survivor indices."""
    n = len(word)
    choices = []
    if n in (11, 8, 5):
        for a in (1, 2):
            rate = F(1, 2) if n == 11 else (1 + e*(1 if n == 11-3*a else -1))/2
            choices.append((word[:1]+word[1+a:], rate))
    if n in (11, 10, 9):
        for b in (1, 2):
            rate = F(1, 2) if n == 11 else (1 + e*(-1 if opposite else 1)*(1 if n == 11-b else -1))/2
            choices.append((word[:n-1-3*b]+word[-1:], rate))
    return choices


def exact_paths(word, e, opposite=True):
    # Coefficients in s = exp(-t). Each event lowers exit by one, so an
    # ordered path of depth d has time factor s^(exit-d)*(1-s)^d/d!.
    totals = {}
    edges = {}
    initial = sum(rate for _, rate in deletion_choices(word, e, opposite))
    assert initial in (0, 1, 2)
    def walk(state, weight, depth):
        nexts = deletion_choices(state, e, opposite)
        exit_rate = int(initial)-depth
        assert sum(rate for _, rate in nexts) == exit_rate
        edges[state] = nexts
        coeff = totals.setdefault(state, [F(0)]*3)
        for j in range(depth+1):
            coeff[exit_rate+j] += weight*(-1)**j/(factorial(j)*factorial(depth-j))
        for dest, rate in nexts:
            assert rate > 0 and len(dest) < len(state)
            walk(dest, weight*rate, depth+1)
    walk(word, F(1), 0)
    # Differentiate every potential endpoint and compare with generator inflow.
    assert [sum(c[j] for c in totals.values()) for j in range(3)] == [1, 0, 0]
    for dest, coeff in totals.items():
        assert sum(coeff) == int(dest == word)
        for j in range(3):
            incoming = sum(totals[src][j]*rate for src in totals for child, rate in edges[src] if child == dest)
            outgoing = sum(rate for _, rate in edges[dest])
            assert -j*coeff[j] == incoming-outgoing*coeff[j]
    return totals


def alignment_checks():
    def times(a, b):
        out = [F(0)]*(len(a)+len(b)-1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                out[i+j] += u*v
        return out

    def runs(indices):
        blocks = []
        for i in indices:
            if not blocks or blocks[-1][-1]+1 != i:
                blocks.append([])
            blocks[-1].append(i)
        return blocks

    zero = [F(0)]*3
    for n in range(3, 12):
        word = tuple(range(n))
        # Check all possible alignments, including forbidden patterns. Empty
        # isolated factors make the complete product zero.
        masks = []
        for mask in range(1 << n):
            child = tuple(i for i in word if mask >> i & 1)
            gaps = runs(i for i in word if i not in child)
            isolated = [tuple(j for j in word if j not in gap) for gap in gaps]
            masks.append((child, isolated))
        for e in (F(-6,7), F(-1,2), F(0), F(1,3), F(5,6)):
            totals = exact_paths(word, e)
            for child, isolated in masks:
                full = totals.get(child, zero)
                if not isolated:
                    assert child == word
                    continue
                if any(u not in totals for u in isolated):
                    assert full == zero
                    continue
                lhs = full
                rhs = totals[isolated[0]]
                for u in isolated[1:]:
                    lhs = times(lhs, totals[word])
                    rhs = times(rhs, totals[u])
                assert lhs == rhs
    word = tuple(range(11))
    # Reversing the sign on one side preserves exits and destroys the identity.
    broken = exact_paths(word, F(1, 2), opposite=False)
    left = word[:1]+word[2:]
    right = word[:7]+word[-1:]
    both = word[:1]+word[2:7]+word[-1:]
    assert times(broken[both], broken[word]) != times(broken[left], broken[right])
    for n in (0, 1, 2, 12, 16):
        word = tuple(range(n))
        assert exact_paths(word, F(1, 3)) == {word: [1, 0, 0]}
    return "Exact polynomial forward equations and isolated gap products on labelled words"


def main():
    counts = {"models": 0, "state_balance_checks": 0, "generator_profile_entries": 0,
              "generator_power_entries": 0, "permutation_history_targets": 0,
              "scalar_two_probe_checks": 0, "three_site_parameter_checks": 0,
              "boundary_gap_checks": 0}
    models = []
    for n in range(8):
        models.append((n, unit_rates(n)))
        if n >= 3:
            for a, b, c in combinations(range(n), 3):
                for sign in (-1, 1):
                    fixed = ((1 << n)-1) ^ ((1 << a)|(1 << b)|(1 << c))
                    models.append((n, add_cycle(unit_rates(n), n, fixed, a, b, c, F(sign, 3))))
            # Multiple overlapping, genuinely context-dependent cycles.
            w = unit_rates(n)
            for j, (a, b, c) in enumerate(combinations(range(n), 3)):
                add_cycle(w, n, 0, a, b, c, F((-1)**j, 8*n*n))
            models.append((n, w))
    for n, w in models:
        result = certificate(n, w)
        assert result["balanced"]
        counts["models"] += 1
        counts["state_balance_checks"] += 1 << n
        unit = unit_rates(n)
        # Direct generator source accumulation vs closed profile response.
        for c in [F(0), F(1, 3), F(1), F(2), F(5, 2)]:
            vector = [c ** (n-s.bit_count()) for s in range(1 << n)]
            actual = forward(n, w, vector)
            assert actual == forward(n, unit, vector)
            expected = []
            for s in range(1 << n):
                k, d = s.bit_count(), n-s.bit_count()
                expected.append((d*c**(d-1) if d else F(0)) - k*c**d)
            assert actual == expected
            counts["generator_profile_entries"] += 1 << n
        # Equality of Taylor coefficients of the literal generator exponential.
        a = [F(0) for _ in range(1 << n)]
        a[-1] = F(1)
        b = a[:]
        for _ in range(13):
            assert a == b
            counts["generator_power_entries"] += 1 << n
            a, b = forward(n, w, a), forward(n, unit, b)
        if n <= 5:
            for s in range(1 << n):
                assert raw_history_weight(n, w, s) == factorial(n-s.bit_count())
                counts["permutation_history_targets"] += 1
    # Exact converse algebra at two probes, including deliberately unbalanced values.
    for n in range(1, 8):
        for k in range(n+1):
            for entry, exit_ in product([F(j, 2) for j in range(17)], repeat=2):
                d = n-k
                if d == 0 and entry:
                    continue  # No incoming transitions to the full state.
                responses = []
                for c in (F(1), F(2)):
                    left = entry*c**max(0, d-1)-exit_*c**d
                    right = d*c**max(0, d-1)-k*c**d
                    responses.append(left == right)
                assert all(responses) == (entry == d and exit_ == k)
                counts["scalar_two_probe_checks"] += 1
    # Complete n=3 parameter family and all valid rates nonnegative.
    for j in range(-16, 17):
        e = F(j, 16)
        w = cycle_rates(e)
        assert certificate(3, w)["balanced"]
        assert w[3, 0]-w[7, 0] == e
        assert w[7, 0]*w[6, 1]+w[7, 1]*w[5, 0] == 2
        for c in [F(0), F(1, 4), F(1), F(3)]:
            # At t=log(1+c), exp(-2t)=(1+c)^-2; exact rational gap.
            base = (1+c) ** -2
            both = base*c*c
            one0, one1, none = (1-e)*base*c, (1+e)*base*c, base
            gap = both-one0*one1/none
            assert gap == base*e*e*c*c
            assert (gap > 0) == (e != 0 and c > 0)
            counts["boundary_gap_checks"] += 1
        counts["three_site_parameter_checks"] += 1
    # Check ranks independently for the single-site model.
    dimensions = {}
    for n in range(1, 7):
        edges, m = balance_matrix(n)
        dimension = len(edges)-rank(m)
        dimensions[n] = dimension
        assert dimension == (n-4)*2**(n-1)+n+2
    assert dimensions[1] == dimensions[2] == 0 and dimensions[3] == 1
    report = {"status": "passed", "alignment_products": alignment_checks(), "counts": counts,
              "diagnostic_affine_dimensions": dimensions,
              "method": "Exact fractions, direct generator accumulation, independent history enumeration.",
              "limits": "Finite checks do not prove general theorems or kernel-check Lean."}
    print(json.dumps(report, indent=2))
    Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
