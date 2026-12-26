"""Exact finite-menu tests for nonstationary and stationary quartets."""
from itertools import combinations
from math import isclose
from rates import Q, certificate, determinant, distance, similarity, vertices


def mix(weights, vectors):
    return tuple(sum(w*x for w, x in zip(weights, row, strict=True))
                 for row in zip(*vectors, strict=True))


def mm(x, y):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*y)] for row in x]


def transpose(x):
    return list(map(list, zip(*x)))


def reset(freq, survival, rate):
    s = survival**rate
    return [[s*(i == j) + (1-s)*freq[j] for j in range(2)] for i in range(2)]


def data(r):
    # Leaves a and b descend from the root. Leaves c and d share an internal edge.
    root = [[Q(2, 5), 0], [0, Q(3, 5)]]
    center = reset([Q(1, 5), Q(4, 5)], Q(1, 3), r)
    parent = mm(root, center)
    u, v = map(sum, transpose(parent))
    diag = [[u, 0], [0, v]]
    tips = [reset([Q(i, 6), 1-Q(i, 6)], Q(9999, 10000), r)
            for i in range(1, 5)]
    joints = []
    for i, j in combinations(range(4), 2):
        mid = root if j < 2 else (diag if i >= 2 else parent)
        J = mm(mm(transpose(tips[i]), mid), tips[j])
        joints.append(J)
        left = similarity(mm(root if i < 2 else diag, tips[i]))
        right = similarity(mm(root if j < 2 else diag, tips[j]))
        between = similarity(parent) if i < 2 <= j else 1
        assert similarity(J) == left * between * right
    return joints


def pooled_test():
    rates = (0, 1, 4, 13)
    weights = (Q(6, 10), Q(2, 10), Q(2, 10), Q(0))
    rows = [data(r) for r in rates]
    columns = [(Q(r), *(x for joint in row for part in joint for x in part))
               for r, row in zip(rates, rows)]
    target = mix(weights, columns)
    assert target[0] == 1
    assert list(vertices(columns, target)) == [weights]
    intervals = []
    lengths = []
    for joints in zip(*rows):
        h = sum(w*(j[0][1]+j[1][0]) for w, j in zip(weights, joints))
        intervals.append((h, h))
        lengths.append(distance(weights, list(map(similarity, joints))))
    assert certificate(intervals, Q(1, 6))
    assert not certificate([(0, 1)]*6, Q(1, 6))
    ab, ac, ad, bc, bd, cd = lengths
    assert ab+cd < ac+bd and isclose(ac+bd, ad+bc)


def examples():
    assert determinant([[0, 1], [1, 0]]) == -1
    assert list(vertices([(0,), (1,)], (2,))) == []
    assert set(vertices([(0,), (1,), (4,)], (1,))) == {
        (0, 1, 0), (Q(3, 4), 0, Q(1, 4))}
    assert set(vertices([(1,), (1,)], (1,))) == {(0, 1), (1, 0)}
    def v(t):
        return (Q(19, 20)**t + Q(1, 2)**t) / 2
    assert v(12)**2 < v(11)**2 < v(3)*v(21)
    for t in (3, 11, 12, 21):
        joint = [[(v(t)*(i == j) + (1-v(t))/4)/4 for j in range(4)]
                 for i in range(4)]
        assert similarity(joint) == v(t)**6


if __name__ == "__main__":
    examples()
    pooled_test()
    print("Rate constraints, path products and quartet certificates agree.")
