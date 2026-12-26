"""Exact segment log-odds through rational likelihood ratios and a grid recurrence."""

import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from pathlib import Path


@dataclass(frozen=True)
class Markov:
    initial: dict
    transition: dict

    def probability(self, word):
        if not word:
            return F(1)
        return self.initial[word[0]] * prod(self.transition[a][b] for a, b in zip(word, word[1:]))


def independent_rows(a, b):
    states = list(product(a.initial, b.initial))
    return Markov({(x, y): a.initial[x] * b.initial[y] for x, y in states},
                  {(x, y): {(u, v): a.transition[x][u] * b.transition[y][v] for u, v in states}
                   for x, y in states})


def fit_blocks(background, weighted_blocks, pseudocount=F(1)):
    """Estimate row-normalized adjacent-pair counts with positive null shrinkage."""
    counts = Counter()
    transitions = {state: Counter() for state in background.initial}
    for word, weight in weighted_blocks:
        if not word:
            continue
        counts[word[0]] += weight
        for a, b in zip(word, word[1:]):
            transitions[a][b] += weight
    total = sum(counts.values()) + pseudocount
    initial = {a: (counts[a] + pseudocount * p) / total for a, p in background.initial.items()}
    table = {}
    for source, row in transitions.items():
        total = sum(row.values()) + pseudocount
        table[source] = {target: (row[target] + pseudocount * p) / total
                         for target, p in background.transition[source].items()}
    return Markov(initial, table)


def odds_tables(null, alternative):
    boundaries = {state: alternative.initial[state] / p for state, p in null.initial.items()}
    transitions = {state: {next_state: alternative.transition[state][next_state] / p
                           for next_state, p in row.items()}
                   for state, row in null.transition.items()}
    return boundaries, transitions


def segment_odds(tables, diagonal):
    boundary, transition = tables
    return boundary[diagonal[0]] * prod(transition[a][b] for a, b in zip(diagonal, diagonal[1:]))


def chain_alignment(x, y, tables, penalty):
    """Return the optimal product and its half-open (start_x, start_y, length) fragments."""
    boundary, transition = tables
    m, n = len(x), len(y)
    prefix = [[F(1)] * (n + 1) for _ in range(m + 1)]
    ends = [[None] * (n + 1) for _ in range(m + 1)]
    trace = [[0] * (n + 1) for _ in range(m + 1)]
    extend = [[False] * (n + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        for j in range(1, n + 1):
            state = (x[i - 1], y[j - 1])
            score = prefix[i - 1][j - 1] * boundary[state] / penalty
            preceding = ends[i - 1][j - 1]
            if preceding is not None:
                keep = preceding * transition[x[i - 2], y[j - 2]][state]
                if score < keep:
                    score, extend[i][j] = keep, True
            ends[i][j] = score
            prefix[i][j], trace[i][j] = max((prefix[i - 1][j], 0), (prefix[i][j - 1], 1), (score, 2))
    i, j = m, n
    chain = []
    while i > 0 and j > 0:
        if trace[i][j] == 0:
            i -= 1
        elif trace[i][j] == 1:
            j -= 1
        else:
            length = 1
            while extend[i][j]:
                i, j, length = i - 1, j - 1, length + 1
            chain.append((i - 1, j - 1, length))
            i, j = i - 1, j - 1
    return prefix[m][n], list(reversed(chain))


def chain_value(x, y, tables, penalty):
    """Return the optimal chain value using a row of the shorter input's width."""
    boundary, transition = tables
    if len(y) <= len(x):
        height, width = len(x), len(y)
        def pair(i, j):
            return x[i], y[j]
    else:
        height, width = len(y), len(x)
        def pair(i, j):
            return x[j], y[i]

    previous = [(F(1), None)] * (width + 1)
    for i in range(height):
        current = [(F(1), None)]
        for j in range(width):
            state = pair(i, j)
            earlier, ending = previous[j]
            end_here = earlier * boundary[state] / penalty
            if ending is not None:
                end_here = max(end_here, ending * transition[pair(i - 1, j - 1)][state])
            current.append((max(current[-1][0], previous[j + 1][0], end_here), end_here))
        previous = current
    return previous[-1][0]


def prefix_maximum(x, y, tables):
    """Return the maximum of one and the odds of any nonempty diagonal."""
    boundary, transitions = tables
    best = F(1)
    previous = [F()] * len(y)
    for i, first in enumerate(x):
        current = []
        for j, second in enumerate(y):
            state = (first, second)
            odds = boundary[state]
            if i and j:
                odds = max(odds, previous[j - 1] * transitions[x[i - 1], y[j - 1]][state])
            current.append(odds)
            best = max(best, odds)
        previous = current
    return best


def reference_chain(x, y, null, alternative, penalty):
    @cache
    def advance(a, b):
        best = F(1)
        for i in range(a, len(x)):
            for j in range(b, len(y)):
                for length in range(1, min(len(x) - i, len(y) - j) + 1):
                    word = tuple(zip(x[i:i + length], y[j:j + length]))
                    value = alternative.probability(word) / (null.probability(word) * penalty)
                    best = max(best, value * advance(i + length, j + length))
        return best

    return advance(0, 0)


def iid(alphabet):
    p = dict.fromkeys(alphabet, F(1, len(alphabet)))
    return Markov(p, dict.fromkeys(alphabet, p))


def parity_model(null):
    return Markov(null.initial, {p: {q: F(3, 8) if (p[0] == p[1]) == (q[0] == q[1]) else F(1, 8)
                                       for q in null.initial} for p in null.initial})


def concentrated_model(null):
    return Markov({p: F(9, 10) if p == (0, 0) else F(1, 30) for p in null.initial},
                  {p: {q: F(9, 10) if p == q else F(1, 30) for q in null.initial} for p in null.initial})


def finite_checks():
    uniform = iid((0, 1))
    serial = Markov({0: F(3, 7), 1: F(4, 7)},
                    {0: {0: F(2, 3), 1: F(1, 3)}, 1: {0: F(1, 4), 1: F(3, 4)}})
    joint_iid = independent_rows(uniform, uniform)
    joint_serial = independent_rows(serial, uniform)
    assert sum(serial.initial[a] * serial.transition[a][0] for a in (0, 1)) == serial.initial[0]
    design = [(uniform, uniform, joint_iid, parity_model(joint_iid)),
              (uniform, uniform, joint_iid, concentrated_model(joint_iid)),
              (serial, uniform, joint_serial, concentrated_model(joint_serial))]
    chain_cases = likelihood_cases = scan_cases = nontrivial = 0
    for left, right, null, alternative in design:
        tabs = odds_tables(null, alternative)
        for m, n in product(range(1, 5), repeat=2):
            threshold_masses = Counter()
            for x in product((0, 1), repeat=m):
                for y in product((0, 1), repeat=n):
                    for penalty in (F(1), F(3, 2), F(m * n)):
                        best, traceback = chain_alignment(x, y, tabs, penalty)
                        assert best == reference_chain(x, y, null, alternative, penalty)
                        i0 = j0 = 0
                        values = []
                        for i, j, length in traceback:
                            assert i >= i0 and j >= j0 and length > 0
                            i0, j0 = i + length, j + length
                            values.append(segment_odds(tabs, tuple(zip(x[i:i0], y[j:j0]))) / penalty)
                        assert i0 <= m and j0 <= n and prod(values) == best
                        chain_cases += 1
                    maximum = prefix_maximum(x, y, tabs)
                    independent_maximum = F(1)
                    for i, j in product(range(m), range(n)):
                        for length in range(1, min(m - i, n - j) + 1):
                            word = tuple(zip(x[i:i + length], y[j:j + length]))
                            ratio = segment_odds(tabs, word)
                            assert ratio == alternative.probability(word) / null.probability(word)
                            independent_maximum = max(independent_maximum, ratio)
                            likelihood_cases += 1
                    assert independent_maximum == maximum
                    threshold_masses[maximum] += left.probability(x) * right.probability(y)
            assert sum(threshold_masses.values()) == 1
            cumulative = F()
            for ratio in sorted(threshold_masses, reverse=True):
                cumulative += threshold_masses[ratio]
                assert cumulative <= min(F(1), m * n / ratio)
                scan_cases += 1
                nontrivial += int(ratio > m * n)
    assert nontrivial > 0
    a, b = (0, 0), (0, 1)
    odds = odds_tables(joint_iid, parity_model(joint_iid))
    assert segment_odds(odds, (a, a, b, b)) == F(9, 8)
    assert segment_odds(odds, (a, b, a, b)) == F(1, 8)

    letters = 'ACDEFGHIKLMNPQRSTVWY'
    flat = iid(letters)
    protein_null = independent_rows(flat, flat)
    synthetic_blocks = [(tuple(zip('ACDC', 'ACDA')), F(1)),
                        (tuple(zip('YFWW', 'YIWW')), F(2))]
    fitted = fit_blocks(protein_null, synthetic_blocks, F(2))
    assert len(fitted.initial) == 400 and sum(fitted.initial.values()) == 1
    for row in fitted.transition.values():
        assert len(row) == 400 and sum(row.values()) == 1 and min(row.values()) > 0
    first, second = ('Y', 'Y'), ('F', 'I')
    assert fitted.transition[first][second] == F(401, 800)
    return {'exact_chain_configurations': chain_cases, 'exact_diagonal_odds_checks': likelihood_cases,
            'scan_threshold_checks': scan_cases, 'nontrivial_scan_thresholds': nontrivial,
            'protein_training_rows': len(fitted.initial), 'same_count_diagonal_odds': ['9/8', '1/8']}


if __name__ == '__main__':
    output = json.dumps(finite_checks(), indent=2, sort_keys=True) + '\n'
    expected = Path(__file__).with_name('results.json')
    if expected.exists():
        assert expected.read_text() == output
    print(output, end='')
