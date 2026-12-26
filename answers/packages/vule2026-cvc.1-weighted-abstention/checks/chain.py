"""Reconstruct CVC from clique partitions and check the score law by exact arithmetic."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product


def components(vertices, edges):
    label = {v: v for v in vertices}
    for a, b in edges:
        u, w = label[a], label[b]
        if u != w:
            label = {x: u if y == w else y for x, y in label.items()}
    return label


def chain(n, d):
    cells = [list(range(i * (d + 2), (i + 1) * (d + 2))) for i in range(n + 1)]
    internal = [edge for cell in cells for edge in combinations(cell, 2)]
    bridges = [(a[-1], b[0]) for a, b in zip(cells, cells[1:])]
    vertices = [x for cell in cells for x in cell]

    def partition(votes):
        chosen = [e for e, v in zip(bridges, votes) if v > 0]
        label = components(vertices, internal + chosen)
        for edge, v in zip(bridges, votes):
            if not v:
                for x in edge:
                    label[x] = -(x + 1)
        sizes = Counter(label.values())

        def vote(a, b):
            if min(sizes[label[a]], sizes[label[b]]) == 1:
                return 0
            return 1 if label[a] == label[b] else -1

        assert tuple(vote(*e) for e in bridges) == votes
        return [vote(*e) for e in internal + bridges]

    full = {v: partition(v) for v in product((-1, 1), repeat=n)}
    partial = {v: partition(v) for v in product((-1, 0, 1), repeat=n)}
    for a, b, c in product(full, full, partial):
        favored = sum(z * (x - y) for x, y, z in zip(a, b, c)) > 0
        weights = (3, 1, 1) if favored else (1, 3, 1)
        rows = zip(internal + bridges, zip(full[a], full[b], partial[c]))
        kept = []
        for edge, votes in rows:
            yes = sum(w for w, v in zip(weights, votes) if v > 0)
            eligible = sum(w for w, v in zip(weights, votes) if v)
            if yes and 2 * yes >= eligible:
                kept.append(edge)
        label = components(vertices, kept)
        target = a if favored else b
        assert kept == internal + [e for e, v in zip(bridges, target) if v > 0]
        assert all((label[u] == label[v]) == (t > 0)
                   for (u, v), t in zip(bridges, target))


def trials():
    rows = Counter()
    accuracy = Q(0)
    for y, x, w, z in product((-1, 1), (-1, 1), (-1, 1), (-1, 0, 1)):
        p = Q(1, 2) * Q(9 if x == y else 1, 10) * Q(3 if w == y else 2, 5)
        p *= Q(1, 2) if z == 0 else Q(3 if z == y else 2, 10)
        if (x + w + z >= 0) == (y == 1):
            accuracy += p
        rows[z * (x - w) // 2, x == y, w == y] += p
    assert sum(rows.values()) == 1 and accuracy == Q(771, 1000)
    assert sum(k * p for (k, _, _), p in rows.items()) == Q(3, 100)
    assert sum(k * p for (k, a, _), p in rows.items() if a) == Q(9, 250)
    return rows, accuracy


def exact():
    rows, accuracy = trials()
    # A state records total score and whether each full voter is still correct everywhere.
    states = {(0, True, True): Q(1)}
    initial = [0, 27, 10449, 3077109, 816037497, 205244462817, 50065177966065,
               11980014304030065]
    for n in range(65):
        assert sum(states.values()) == 1
        f = sum(p for (k, a, b), p in states.items() if k > 0 and a)
        result = f + sum(p for (k, a, b), p in states.items() if k <= 0 and b)
        if n < len(initial):
            assert f * 250**n == initial[n]
        assert f + Q(147, 250)**n <= result <= f + Q(3, 5)**n
        assert (result > accuracy**n) == (n >= 5)
        assert (result < accuracy**n) == (0 < n < 5)
        if n in (4, 5):
            print(f'N={n} weighted {result}, majority {accuracy**n}')
        nxt = defaultdict(Q)
        for (k, a, b), p in states.items():
            for (s, x, y), mass in rows.items():
                nxt[k + s, a and x, b and y] += p * mass
        states = nxt


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    chain(0, 2)
    chain(3, 2)
    chain(3, 4)
    chain(4, 2)
    exact()
