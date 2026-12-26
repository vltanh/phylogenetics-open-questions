#!/usr/bin/env python3
"""Exact, dependency-free checker for binary alignment stretch certificates.

Usage: python checks/verify.py [--certificate path.json] [--no-dp]
The JSON input is one certificate or a list. Each certificate supplies n,
mode ('pair' or 'triple'), binary words of length n, an integer grid table
in lexicographic product(range(n+1), repeat=3) order, and an upper witness
as nonempty three-bit masks. No optimization solver is used or trusted.
"""
from __future__ import annotations
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path


def column_cost(chars):
    return sum(a != b for a, b in combinations(chars, 2))


def check_certificate(cert):
    n, words, mode = cert['n'], cert['words'], cert['mode']
    assert isinstance(n, int) and n > 0
    assert mode in ('pair', 'triple')
    rows = 2 if mode == 'pair' else 3
    assert len(words) == rows and all(len(w) == n and set(w) <= {'0', '1'} for w in words)
    table = cert['values']
    assert len(table) == (n+1)**3 and all(type(x) is int for x in table)
    def value(p):
        return table[((n+1)*p[0]+p[1])*(n+1)+p[2]]
    count = 0
    for cell in product(range(n), repeat=3):
        for order in permutations(range(3)):
            p = list(cell)
            gradients = [None] * 3
            for axis in order:
                before = value(p)
                p[axis] += 1
                gradients[axis] = value(p) - before
            for mask in range(8):
                char = [words[i][cell[i]] if mask >> i & 1 else '-' for i in range(rows)]
                lhs = sum(gradients[i] for i in range(3) if mask >> i & 1)
                rhs = column_cost(char)
                assert lhs <= rhs, (cert['name'], cell, order, mask, lhs, rhs)
                count += 1
    p = [0, 0, 0]
    score = 0
    for mask in cert['witness']:
        assert type(mask) is int and 1 <= mask < 8
        char = []
        for i in range(3):
            if mask >> i & 1:
                assert i < rows and p[i] < n
                char.append(words[i][p[i]])
            elif i < rows:
                char.append('-')
        score += column_cost(char)
        p = [p[i]+(mask >> i & 1) for i in range(3)]
    endpoint = [n, n, n if rows == 3 else 0]
    assert p == endpoint
    assert score == cert['cost'] == value(endpoint) - value((0, 0, 0))
    return count


def exact_cost(words):
    """Independent ordinary multidimensional global-alignment DP."""
    rows = len(words)
    sizes = [len(w) for w in words]
    dp = {(0,) * rows: 0}
    for p in product(*(range(n+1) for n in sizes)):
        if not any(p):
            continue
        best = sum(sizes) * rows + 1
        for mask in range(1, 1 << rows):
            if any((mask >> i & 1) and p[i] == 0 for i in range(rows)):
                continue
            prev = tuple(p[i]-(mask >> i & 1) for i in range(rows))
            col = [words[i][p[i]-1] if mask >> i & 1 else '-' for i in range(rows)]
            best = min(best, dp[prev] + column_cost(col))
        dp[p] = best
    return dp[tuple(sizes)]


@lru_cache(None)
def summary_counts(a, b):
    """Count distinct pairwise paths by (substitutions,deletions,insertions)."""
    if not a:
        return Counter({(0, 0, len(b)): 1})
    if not b:
        return Counter({(0, len(a), 0): 1})
    out = Counter()
    choices = [(a[1:], b, (0, 1, 0)), (a, b[1:], (0, 0, 1)),
               (a[1:], b[1:], (int(a[0] != b[0]), 0, 0))]
    for aa, bb, inc in choices:
        for stat, mult in summary_counts(aa, bb).items():
            out[tuple(x+y for x, y in zip(stat, inc))] += mult
    return out


def optimal_profiles(a, b):
    counts = summary_counts(a, b)
    cost = min(map(sum, counts))
    return {stat: mult for stat, mult in counts.items() if sum(stat) == cost}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path,
                        default=Path(__file__).with_name('certificates.json'))
    parser.add_argument('--no-dp', action='store_true')
    args = parser.parse_args()
    certs = json.loads(args.certificate.read_text())
    if isinstance(certs, dict):
        certs = [certs]
    counts = {c['name']: check_certificate(c) for c in certs}
    checks = 0
    if not args.no_dp:
        for cert in certs:
            for t in range(1, 7):
                words = [''.join(letter*t for letter in w) for w in cert['words']]
                value = exact_cost(words)
                assert value == cert['cost']*t, (cert['name'], t, value)
                checks += 1
    X, Y, G, B = '0001', '0110', '1011', '1101'
    assert optimal_profiles(X, Y) == {(3, 0, 0): 1, (1, 1, 1): 5}
    assert optimal_profiles(X, G) == optimal_profiles(X, B) == {(2, 0, 0): 1}
    assert optimal_profiles(Y, G) == optimal_profiles(Y, B) == {(0, 1, 1): 1}
    report = {
        'status': 'passed',
        'certificate_inequalities_including_zero_masks': counts,
        'total_certificate_inequalities': sum(counts.values()),
        'primal_witnesses': len(certs),
        'independent_stretched_dp_checks': checks,
        'profile_checks': 5,
        'arithmetic': 'exact Python integers',
        'lean_compilation': 'not run',
        'kernel_comparator_nanoda': 'not run',
    }
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
