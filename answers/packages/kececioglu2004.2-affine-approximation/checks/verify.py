#!/usr/bin/env python3
"""Exact small-instance checks for affine profile merging."""

from itertools import combinations, product
from random import Random

MOVES = ((1, 0), (0, 1), (1, 1))
GAP = '-'


def paths(m, n):
    if m == n == 0:
        yield ()
    for a, b in MOVES:
        if a <= m and b <= n:
            for rest in paths(m - a, n - b):
                yield ((a, b),) + rest


def projected_cost(left, right, path, gamma, extension):
    i = j = 0
    previous = 0
    score = 0
    for a, b in path:
        x = left[i] if a else GAP
        y = right[j] if b else GAP
        i += a
        j += b
        if x == y == GAP:
            continue
        if x != GAP and y != GAP:
            score += x != y
            previous = 0
        else:
            side = 1 if y == GAP else -1
            score += extension + (gamma if previous != side else 0)
            previous = side
    return score


def score(A, B, weights, path, gamma, extension):
    return sum(w * projected_cost(A[p], B[q], path, gamma, extension)
               for (p, q), w in weights.items())


def longest_gap(row):
    return max((len(block) for block in row.replace('0', '1').split('1')), default=0)


def ending_state(row_a, row_b, i, j, suffix):
    for a, b in reversed(suffix):
        x = row_a[i - 1] if a else GAP
        y = row_b[j - 1] if b else GAP
        if x != GAP or y != GAP:
            return (y == GAP) - (x == GAP)
        i -= a
        j -= b
    return 0


def merge_by_suffix(A, B, weights, gamma, extension):
    m, n = len(A[0]), len(B[0])
    window = 1 + max((longest_gap(A[p]) + longest_gap(B[q])
                      for (p, q), w in weights.items() if w), default=0)
    states = [[{} for _ in range(n + 1)] for _ in range(m + 1)]
    states[0][0][()] = (0, None)
    for i in range(m + 1):
        for j in range(n + 1):
            for suffix, (prefix_cost, _) in states[i][j].items():
                for a, b in MOVES:
                    u, v = i + a, j + b
                    if u > m or v > n:
                        continue
                    new_cost = prefix_cost
                    for (p, q), weight in weights.items():
                        x = A[p][i] if a else GAP
                        y = B[q][j] if b else GAP
                        if x == y == GAP:
                            continue
                        if x != GAP and y != GAP:
                            new_cost += weight * (x != y)
                            continue
                        current = 1 if y == GAP else -1
                        last = ending_state(A[p], B[q], i, j, suffix)
                        new_cost += weight * (extension + gamma * (current != last))
                    key = (suffix + ((a, b),))[-window:]
                    if key not in states[u][v] or new_cost < states[u][v][key][0]:
                        states[u][v][key] = (new_cost, (i, j, suffix, (a, b)))
    i, j = m, n
    suffix = min(states[m][n], key=lambda k: states[m][n][k][0])
    value = states[i][j][suffix][0]
    steps = []
    while previous := states[i][j][suffix][1]:
        i, j, suffix, move = previous
        steps.append(move)
    return value, tuple(reversed(steps))


def graph_profiles(n, edges):
    A, B = [], []
    for u, v in edges:
        a, b = [GAP] * (2 * n), [GAP] * (3 * n)
        a[2 * u + 1] = a[2 * v + 1] = '1'
        b[3 * u:3 * u + 3] = '010'
        b[3 * v:3 * v + 3] = '-10'
        A.append(''.join(a))
        B.append(''.join(b))
    A.append('0-' * n)
    B.append('0--' * n)
    m = len(edges)
    weights = {(x, x): 1 for x in range(m)}
    weights[m, m] = 2 * m
    return A, B, weights


def cut_witness(cut):
    path = []
    for right in cut:
        path.append((1, 1))
        path.extend(((0, 1), (1, 1)) if right else ((1, 1), (0, 1)))
    return tuple(path)


def check_cut():
    cases = 0
    for n, edges in (
        (2, [(0, 1)]), (3, [(0, 1), (1, 2)]), (3, list(combinations(range(3), 2)))
    ):
        A, B, weights = graph_profiles(n, edges)
        maximum = 0
        for cut in product((False, True), repeat=n):
            value = sum(cut[u] != cut[v] for u, v in edges)
            assert score(A, B, weights, cut_witness(cut), 2, 1) == 9 * len(edges) - value
            maximum = max(maximum, value)
        candidates = [score(A, B, weights, p, 2, 1) for p in paths(2 * n, 3 * n)]
        cases += len(candidates)
        assert min(candidates) == 9 * len(edges) - maximum
    print(f'{cases} exhaustive merges verify the cut identity on three graphs')


def check_suffix_and_bound():
    rng = Random(640)
    for case in range(105):
        m, n = rng.randrange(1, 5), rng.randrange(1, 5)
        k, l = rng.randrange(1, 4), rng.randrange(1, 4)
        make = lambda rows, width: [
            ''.join('0' if r == 0 else rng.choice('-01') for _ in range(width)) for r in range(rows)
        ]
        A, B = make(k, m), make(l, n)
        weights = {(p, q): rng.randrange(4) for p in range(k) for q in range(l)}
        gamma = rng.randrange(6)
        extension = rng.randrange(1, 5)
        available = list(paths(m, n))
        scores = [score(A, B, weights, path, gamma, extension) for path in available]
        best = min(scores)
        suffix_value, witness = merge_by_suffix(A, B, weights, gamma, extension)
        assert suffix_value == best == score(A, B, weights, witness, gamma, extension)
        plain = min(available, key=lambda p: score(A, B, weights, p, 0, extension))
        actual = score(A, B, weights, plain, gamma, extension)
        assert actual * extension <= (extension + gamma) * best
    print('105 exhaustive profile comparisons verify exact suffix witnesses and the approximation bound')


if __name__ == '__main__':
    check_cut()
    check_suffix_and_bound()
