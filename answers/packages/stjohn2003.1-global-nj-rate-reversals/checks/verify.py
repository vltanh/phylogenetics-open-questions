from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


BAD = ((-1, 0, 2), (-1, 1, 20), (-1, -2, 2), (-2, -3, 8),
       (-3, 2, 8), (-2, 3, 19), (-3, 4, 80))
ARMS = (4, 6, 5)


def witness_edges(x):
    return (tuple((-1, i, length) for i, length in enumerate(ARMS) if i != x)
            + ((-1, -2, 2), (-2, x, ARMS[x] - 2), (-2, -3, 6),
               (-3, 3, 36), (-3, 4, 1)))


def graph(edges):
    connection = {}
    for a, b, length in edges:
        connection.setdefault(a, {})[b] = length
        connection.setdefault(b, {})[a] = length
    return connection


def matrix(edges, labels, cap=None):
    connection = graph(edges)
    result = {}
    for label in labels:
        distances = {label: 0}
        queue = deque([label])
        while queue:
            a = queue.popleft()
            for b, length in connection[a].items():
                if b not in distances:
                    distances[b] = distances[a] + length
                    queue.append(b)
        result[label] = {b: F(distances[b] if cap is None else min(distances[b], cap))
                         for b in labels}
    return result


def four_point(distances, labels):
    a, b, c, d = labels
    splits = (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))
    sums = [distances[i][j] + distances[k][l] for (i, j), (k, l) in splits]
    assert sums.count(min(sums)) == 1
    return frozenset(frozenset(pair) for pair in splits[sums.index(min(sums))]), sums


def first_join(data):
    n = len(data)
    rows = {i: sum(ds.values()) for i, ds in data.items()}
    q = {(a, b): (n - 2) * data[a][b] - rows[a] - rows[b]
         for a, b in combinations(data, 2)}
    pair = min(q, key=q.get)
    assert list(q.values()).count(q[pair]) == 1
    return pair, q


def join(data, a, b, mean_update):
    retained = [i for i in data if i not in (a, b)]
    joined = max(data) + 1
    result = {i: {j: data[i][j] for j in retained} for i in retained}
    result[joined] = {joined: F(0)}
    shift = 0 if mean_update else data[a][b] / 2
    for i in retained:
        distance = (data[i][a] + data[i][b]) / 2 - shift
        result[i][joined] = result[joined][i] = distance
    return result, joined


def source_edges_after_five_leaf_nj(data, mean_update):
    (a, b), q = first_join(data)
    reduced, joined = join(data, a, b, mean_update)
    split, _ = four_point(reduced, tuple(reduced))
    partner_set = next(side for side in split if joined in side)
    x, = partner_set - {joined}
    other, = split - {partner_set}
    y, z = sorted(other)
    edges = ((-1, a, 1), (-1, b, 1), (-1, -2, 1),
             (-2, x, 1), (-2, -3, 1), (-3, y, 1), (-3, z, 1))
    return edges, q


def check_bad():
    focal = (0, 1, 2, 3)
    data = matrix(BAD, range(5), cap=50)
    for mean_update in (False, True):
        tree, scores = source_edges_after_five_leaf_nj(data, mean_update)
        assert scores[1, 4] == -201 and sorted(scores.values())[1] == -200
        assert four_point(matrix(tree, focal), focal)[0] == frozenset((frozenset((0, 2)),
                                                                      frozenset((1, 3))))
        true = matrix(BAD, range(5))
        induced = matrix(tree, range(5))
        exact = [four_point(true, q)[0] for q in combinations(range(5), 4)]
        assert sum(four_point(data, q)[0] == t for q, t in zip(combinations(range(5), 4), exact)) == 2
        assert sum(four_point(induced, q)[0] == t for q, t in zip(combinations(range(5), 4), exact)) == 0
    focal_data = {i: {j: data[i][j] for j in focal} for i in focal}
    for extras in range(2, 41):
        labels = tuple(range(4 + extras))
        data = {i: {j: focal_data[i][j] if i < 4 and j < 4 else F(0 if i == j else 50)
                    for j in labels} for i in labels}
        pair, _ = first_join(data)
        assert pair == ((4, 5) if extras == 2 else (0, 2))
    print("Five-leaf accuracy reversal and the remote-clade extension checked exactly.")


def joint_patterns(edges, fidelity):
    connection = graph(edges)

    def likelihood(options, node, parent):
        if node in options:
            return tuple(F(s == options[node]) for s in range(4))
        subtree = [message(options, child, node, length) for child, length in connection[node].items()
                   if child != parent]
        return tuple(prod(values[s] for values in subtree) for s in range(4))

    def message(options, node, parent, length):
        f = fidelity ** length
        below = likelihood(options, node, parent)
        offset = (1 - f) * sum(below) / 4
        return tuple(offset + f * v for v in below)

    return {pattern: sum(likelihood(dict(enumerate(pattern)), -1, None)) / 4
            for pattern in product(range(4), repeat=4)}


def character(pattern, index):
    return (-1) ** sum((state & mark).bit_count() for state, mark in zip(pattern, index))


def check_positive():
    focal = (0, 1, 2, 3)
    for x in (0, 2):
        truth = witness_edges(x)
        data = matrix(truth, range(5), cap=40)
        for mean_update in (False, True):
            tree, q = source_edges_after_five_leaf_nj(data, mean_update)
            assert q[3, 4] == -121
            assert four_point(matrix(tree, focal), focal)[0] == four_point(matrix(truth, focal), focal)[0]
            assert four_point(data, focal)[0] != four_point(matrix(truth, focal), focal)[0]

    fidelity = F(1, 2)
    p, q = [joint_patterns(witness_edges(x), fidelity) for x in (0, 2)]
    assert sum(p.values()) == sum(q.values()) == 1
    for index in product(range(4), repeat=4):
        a = sum(mass * character(pattern, index) for pattern, mass in p.items())
        b = sum(mass * character(pattern, index) for pattern, mass in q.items())
        if index[-1] == 0:
            assert a == b
        else:
            assert max(abs(a), abs(b)) <= fidelity ** 44
    print("Both positive examples and the Fourier path bound checked by exact JC pruning.")


def check_normal_covariance():
    pairs = tuple(combinations(range(5), 2))
    moments = {pair: F(0) for pair in combinations(range(len(pairs)), 2)}
    variance = [F(0) for _ in pairs]
    for states in product(range(4), repeat=5):
        values = [F(1) if states[i] == states[j] else F(-1, 3) for i, j in pairs]
        for i, j in moments:
            moments[i, j] += values[i] * values[j]
        for i, x in enumerate(values):
            variance[i] += x * x / 4 ** 5
    assert all(x == 0 for x in moments.values())
    assert all(x == F(1, 3) for x in variance)
    print("The covariance matrix of the saturated pair statistics checked exactly.")


if __name__ == "__main__":
    check_bad()
    check_positive()
    check_normal_covariance()
