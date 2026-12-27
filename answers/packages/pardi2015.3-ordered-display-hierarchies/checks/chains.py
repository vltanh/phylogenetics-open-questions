"""Enumerate independent switch chains and reconstruct from two off-diagonal tables."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def states(switches):
    return list(product((0, 1), repeat=len(switches)))


def prior(switches, h):
    return prod((1 - p if b else p) for b, (p, _) in zip(h, switches, strict=True))


def transition(switches, h, g):
    def entry(x, y, p, r):
        mass = 1 - p if y else p
        return mass + r * (int(x == y) - mass)

    return prod(entry(x, y, p, r) for x, y, (p, r) in zip(h, g, switches, strict=True))


def matrix(switches):
    h = states(switches)
    pi = [prior(switches, i) for i in h]
    rows = [[transition(switches, i, j) for j in h] for i in h]
    assert sum(pi) == 1
    assert all(sum(row) == 1 and min(row) >= 0 for row in rows)
    assert [sum(pi[i] * row[j] for i, row in enumerate(rows)) for j in range(len(h))] == pi
    return pi, rows


def multiply(a, b):
    cols = list(zip(*b, strict=True))
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in cols] for row in a]


def laws(switches, output):
    names = [output(i) for i in states(switches)]
    pi, transition_matrix = matrix(switches)
    mass = defaultdict(Q)
    for p, i in zip(pi, names, strict=True):
        mass[i] += p
    tables = {}
    power = transition_matrix
    for lag in range(1, 7):
        flat = defaultdict(Q)
        for i, u in enumerate(names):
            for j, v in enumerate(names):
                flat[u, v] += pi[i] * power[i][j]
        assert sum(flat.values()) == 1
        tables[lag] = dict(flat)
        if lag < 6:
            power = multiply(power, transition_matrix)
    return dict(mass), tables


def cube_root(q):
    def root(n):
        i, j = 0, 1
        while j**3 < n:
            j *= 2
        while i < j:
            mid = (i + j) // 2
            if mid**3 < n:
                i = mid + 1
            else:
                j = mid
        assert i**3 == n
        return i

    return Q(root(abs(q.numerator)), root(q.denominator)) * (1 if q > 0 else -1)


def recover(mass, tables, m=3):
    """Use normalized off-diagonal colors and recurse after removing the common return."""
    lags = (m, m * 2)
    keys = list(mass)
    norm = {k: {(i, j): tables[k][i, j] / (mass[i] * mass[j])
                for i in keys for j in keys if i != j} for k in lags}

    def descend(group, values):
        if len(group) == 1:
            return group[0]
        colors = {(i, j): tuple(values[k][i, j] for k in lags)
                  for i in group for j in group if i != j}
        candidates = {}
        for color in set(colors.values()):
            seen = {group[0]}
            todo = [group[0]]
            while todo:
                i = todo.pop()
                for j in group:
                    if j not in seen and colors[i, j] != color:
                        seen.add(j)
                        todo.append(j)
            if len(seen) != len(group):
                candidates[color] = seen
        assert len(candidates) == 1
        (color, side), = candidates.items()
        y = 1 - color[0]
        assert y**2 == 1 - color[1]
        rate = cube_root(y) if m == 3 else y
        assert 0 < abs(rate) < 1
        result = []
        for bit in (True, False):
            sub = [i for i in group if (i in side) == bit]
            p = sum(mass[i] for i in sub) / sum(mass[i] for i in group)
            stripped = {}
            for k in lags:
                scale = 1 + (1 - p) / p * rate**k
                if len(sub) > 1:
                    assert scale > 0
                stripped[k] = {(i, j): values[k][i, j] / scale
                               for i in sub for j in sub if i != j}
            result.append((p, descend(sub, stripped)))
        return rate, frozenset(result)

    return descend(keys, norm)


def evaluate(tree, state):
    node = tree
    while isinstance(node, tuple):
        bit, left, right = node
        node = right if state[bit] else left
    return node


def canonical(tree, switches):
    if isinstance(tree, tuple):
        bit, left, right = tree
        p, r = switches[bit]
        return r, frozenset(((p, canonical(left, switches)), (1 - p, canonical(right, switches))))
    return tree


def fixture(persistence, first):
    if first:
        switches = [(Q(1, 3), persistence), (Q(1, 2), Q(3, 5))]
        tree = (0, 'a', (1, 'd', 'c'))
    else:
        switches = [(Q(2, 3), persistence), (Q(1, 2), Q(3, 5))]
        tree = (0, (1, 'a', 'd'), 'c')
    return switches, tree


def test_hierarchies():
    examples = [
        ([(Q(1, 3), Q(-1, 2)), (Q(1, 3), Q(-1, 2)),
          (Q(1, 2), Q(1, 2)), (Q(1, 2), Q(1, 4))],
         (0, (1, 'a', 'b'), (2, 'c', (3, 'd', 'e')))),
        ([(Q(1, 2), Q(1, 2)), (Q(1, 2), Q(-1, 2)),
          (Q(1, 2), Q(1, 2)), (Q(1, 2), Q(1, 4))],
         (0, 'a', (1, (2, 'b', 'c'), (3, 'd', 'e')))),
        ([], 'single'),
    ]
    for switches, tree in examples:
        mass, tables = laws(switches, lambda h: evaluate(tree, h))
        assert recover(mass, tables) == canonical(tree, switches)
    _, rows = matrix(examples[0][0])
    assert min(rows[i][i] for i in range(len(rows))) == 0
    data = []
    for first in (True, False):
        switches, tree = fixture(Q(1, 2), first)
        mass, tables = laws(switches, lambda h: evaluate(tree, h))
        for m in (1, 3):
            assert recover(mass, tables, m) == canonical(tree, switches)
        c = [mass['a'] * (1 - mass['a'])]
        c.extend(tables[k]['a', 'a'] - mass['a']**2 for k in (1, 2))
        d = c[0] * c[2] - c[1]**2
        assert d == 0 if first else d > 0
        data.append((mass, tables))
    (u, a), (v, b) = data
    assert u == v and a[1] == b[1] and a[2] != b[2]
    print("Exact switch enumeration confirms reconstruction and the one-lag collision.")


if __name__ == '__main__':
    test_hierarchies()
