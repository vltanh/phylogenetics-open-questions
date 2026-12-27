"""Independent alignment enumeration and exact posterior and separation tests."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from random import Random

from weighted_ama import decode, distance, is_metric, margin


@lru_cache(maxsize=None)
def increasing_alignments(n, m):
    if not n or not m:
        return frozenset({frozenset()})
    left_skip = increasing_alignments(n - 1, m)
    right_skip = increasing_alignments(n, m - 1)
    last_match = frozenset(state | {(n - 1, m - 1)}
                           for state in increasing_alignments(n - 1, m - 1))
    return left_skip | right_skip | last_match


def partner_distance(a, b, left, right):
    """Endpoint-additive score calculated from changed partners."""
    left_a, left_b = dict(a), dict(b)
    right_a, right_b = ({j: i for i, j in state} for state in (a, b))
    return (sum(w for i, w in enumerate(left) if left_a.get(i) != left_b.get(i))
            + sum(w for j, w in enumerate(right) if right_a.get(j) != right_b.get(j)))


def path_reference(left, right, match):
    """Enumerate every increasing alternating path by its starting position."""
    def extensions(on_left, previous_left, previous_right, accumulated):
        if on_left:
            for j in range(previous_right + 1, len(right)):
                extended = accumulated + match[previous_left][j]
                yield extended + right[j]
                yield from extensions(False, previous_left, j, extended)
        else:
            for i in range(previous_left + 1, len(left)):
                extended = accumulated + match[i][previous_right]
                yield extended + left[i]
                yield from extensions(True, i, previous_right, extended)

    return min(cost for node in (True, False)
               for i, endpoint in enumerate(left if node else right)
               for cost in extensions(node, i if node else -1, -1 if node else i, endpoint)) / 2


def check_exact_cases():
    rng = Random(1634)
    for n, m in ((1, 4), (4, 1), (2, 5), (5, 2), (3, 4)):
        states = increasing_alignments(n, m)
        for _ in range(10):
            left = tuple(Q(rng.randrange(6), 3) for _ in range(n))
            right = tuple(Q(rng.randrange(6), 5) for _ in range(m))
            additive = tuple(tuple(a + b for b in right) for a in left)
            for a, b in combinations(states, 2):
                assert distance(a, b, left, right, additive) == partner_distance(a, b, left, right)
            weights = tuple(tuple(Q(rng.randrange(5), 2) for _ in range(m)) for _ in range(n))
            best, path = margin(left, right, weights)
            assert (best, ()) == margin(left, right, weights, with_path=False)
            assert best == path_reference(left, right, weights)
            assert best == min(distance(a, b, left, right, weights) for a, b in combinations(states, 2))
            a, b = frozenset(path[::2]), frozenset(path[1::2])
            assert a in states and b in states and a != b
            assert distance(a, b, left, right, weights) == best


def check_decoding():
    states = increasing_alignments(3, 2)
    a, b = frozenset({(0, 0), (1, 1)}), frozenset({(2, 0)})
    distributions = ({a: Q(2, 7), b: Q(5, 7)}, {frozenset(): Q(1)})
    left, right = (Q(2), Q(-1), Q(4)), (Q(2), Q(1))
    weights = ((Q(3), Q(5)), (Q(-4), Q(2)), (Q(0), Q(1)))
    for law in distributions:
        probs = tuple(tuple(sum(weight for state, weight in law.items() if (i,j) in state)
                            for j in range(2)) for i in range(3))
        def risk(state):
            return sum(weight * distance(state, other, left, right, weights)
                       for other, weight in law.items())
        answer = decode(left, right, weights, probs)
        assert answer in states and risk(answer) == min(map(risk, states))
    assert is_metric((0,), (3, -2, 0), ((-2, 3, 1),))
    assert not is_metric((0,), (3, -2, 0), ((-3, 3, 1),))
    for n, m in ((0, 0), (0, 3), (2, 0)):
        lw, rw = (1,) * n, (1,) * m
        mw = tuple((1,) * m for _ in range(n))
        assert is_metric(lw, rw, mw) and margin(lw, rw, mw) == (None, ())
        assert decode(lw, rw, mw, tuple((0,) * m for _ in range(n))) == frozenset()


if __name__ == '__main__':
    check_exact_cases()
    check_decoding()
    print('PASS: independently enumerated ordered paths, partner distances, signed decodes, and row boundaries')
