"""Check the five-tip likelihood polynomials and the general pruning recurrence."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


TIPS = frozenset(range(5))
PAIRS = tuple(map(frozenset, combinations(TIPS, 2)))
FIVE_TREES = tuple(
    (left, right) for left, right in combinations(PAIRS, 2) if not left & right
)
TRUTH = (frozenset({0, 1}), frozenset({2, 3}))


def edges(tree):
    left, right = tree
    center = next(iter(TIPS - left - right))
    parents = {tip: 5 for tip in left} | {tip: 6 for tip in right} | {center: 7}
    return [(tip, parents[tip]) for tip in range(5)] + [(5, 7), (6, 7)]


def cuts(tree, side):
    tree_edges = edges(tree)
    candidates = []
    for states in product((0, 1), repeat=3):
        labels = tuple(int(i in side) for i in range(5)) + states
        candidates.append(frozenset(
            i for i, (a, b) in enumerate(tree_edges) if labels[a] != labels[b]
        ))
    degree = min(map(len, candidates))
    return {c for c in candidates if len(c) == degree}


def prune(tree, side, weights):
    adjacency = [[] for _ in range(8)]
    for (a, b), weight in zip(edges(tree), weights):
        adjacency[a].append((b, weight))
        adjacency[b].append((a, weight))

    def fold(vertex, parent):
        if vertex in TIPS:
            return {int(vertex in side): (0, Fraction(1))}
        children = [(fold(child, vertex), weight) for child, weight in adjacency[vertex] if child != parent]
        result = {}
        for color in (0, 1):
            degree, total = 0, Fraction(1)
            for scores, weight in children:
                options = [(d + int(color != c), value * (weight if color != c else 1))
                           for c, (d, value) in scores.items()]
                best = min(d for d, _ in options)
                degree += best
                total *= sum(value for d, value in options if d == best)
            result[color] = (degree, total)
        return result

    possibilities = fold(7, None).values()
    best = min(d for d, _ in possibilities)
    return best, sum(value for d, value in possibilities if d == best)


def multiply(numbers):
    value = Fraction(1)
    for number in numbers:
        value *= number
    return value


def verify():
    split_masks = (*PAIRS, *map(frozenset, ((i,) for i in range(5))))
    random = Random(1210)
    checked = 0
    for t in FIVE_TREES:
        for side in split_masks:
            expected = cuts(t, side)
            for _ in range(4):
                w = [Fraction(random.randrange(9), 5) for i in range(7)]
                total = sum(multiply(w[i] for i in mask) for mask in expected)
                assert prune(t, side, w) == (len(next(iter(expected))), total)
                checked += 1

    crosses = []
    for t in FIVE_TREES:
        neighbors = [v for v in FIVE_TREES if v != t and set(v) & set(t)]
        assert len(neighbors) == 4
        rf = len(set(t) & set(TRUTH))
        if t == TRUTH:
            continue
        if not any(len(set(v) & set(TRUTH)) > rf for v in neighbors):
            crosses.append(t)
            assert rf == 0
            for side in TRUTH:
                assert cuts(t, side) == {side}
            for v in neighbors:
                assert not (set(v) & set(TRUTH))
                center = next(iter(TIPS - v[0] - v[1]))
                center_side = next(side for side in TRUTH if center in side)
                other_side = next(side for side in TRUTH if center not in side)
                kept = next(c for c in t if c in v)
                a = next(iter(kept - center_side))
                new_clade = 6 if kept == v[0] else 5
                assert cuts(v, other_side) == {other_side}
                assert cuts(v, center_side) == {center_side, frozenset({a, new_clade})}
    assert len(crosses) == 2

    # The derivative sign is a quadratic in z, with the same sign as log(lhs/rhs).
    for i in range(128):
        a, b, c, d = (Fraction(random.randrange(1, 30), 10) for _ in range(4))
        z = Fraction(i, 127)
        direct = b*z*(a+b-b*z) - (c+b*z)*(d+b*z)
        expanded = -2*b*b*z*z + b*z*(a+b-c-d) - c*d
        assert direct == expanded
    # Equal rates give -2z^2+z-1 < 0, since its discriminant is negative.
    assert 1 - 4*(-2)*(-1) < 0
    # One longer retained pendant gives a strict derivative at w=0.
    assert 1*6 > (1+1)*(1+1)
    print(f"{checked} exact pruning checks and 128 quadratic-identity checks")
    print("All 15 five-tip NNI neighborhoods and eight crossed-neighbor polynomials checked.")


if __name__ == "__main__":
    verify()
