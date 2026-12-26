"""Exact checks for five-leaf JC kernels, padded NNI paths and the hot swap argument."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

LEAVES = tuple(range(1, 6))
TREES = tuple((a, b) for a, b in combinations(combinations(LEAVES, 2), 2)
              if set(a).isdisjoint(b))
A = ((1, 2), (3, 4))
B = ((1, 4), (2, 3))
PATTERN = (0, 0, 1, 1, 2)
STATES = range(4)
BRANCHES = ((F(1, 24),) * 7, (F(1, 8),) * 7)
SPACE = tuple(product(TREES, BRANCHES))


def quartet(tree, leaf):
    cherry = next(c for c in tree if leaf not in c)
    return frozenset((frozenset(cherry), frozenset(LEAVES) - {leaf} - set(cherry)))


def nni(tree):
    central, = set(LEAVES).difference(*tree)
    result = {tree}
    for a, b in (tree, tree[::-1]):
        for i in b:
            result.add(tuple(sorted((a, tuple(sorted((central, i)))))))
    return result


def transition(edge, a, b):
    return 1 - 3 * edge if a == b else edge


def probability(state):
    tree, lengths = state
    central, = set(LEAVES).difference(*tree)
    total = 0
    for root, u, v in product(STATES, repeat=3):
        parent = {leaf: s for cherry, s in zip(tree, (u, v)) for leaf in cherry}
        parent[central] = root
        total += (transition(lengths[5], root, u) * transition(lengths[6], root, v)
                  * prod(transition(lengths[i - 1], parent[i], PATTERN[i - 1])
                         for i in LEAVES))
    return total / 4


def matrix_power_three(kernel):
    def times(x, y):
        return [[sum(i * j for i, j in zip(row, col)) for col in zip(*y)] for row in x]

    return times(times(kernel, kernel), kernel)


def check_chain(scores, power):
    # Duplicate the same site. Heating exponents 0, 1/2, 1 give rational weights.
    m = len(SPACE)
    hot = [s ** power for s in scores]
    cold = [s ** 2 for s in scores]
    proposal = F(1, 5 * len(BRANCHES))
    rows = []
    for i, (t, _) in enumerate(SPACE):
        row = [proposal * min(1, hot[j] / hot[i]) if u in nni(t) else F(0)
               for j, (u, _) in enumerate(SPACE)]
        row[i] += 1 - sum(row)
        assert min(row) >= 0 and sum(row) == 1
        rows.append(row)
    assert all(hot[i]*rows[i][j] == hot[j]*rows[j][i]
               for i, j in product(range(m), repeat=2))
    cubed = matrix_power_three(rows)
    # Restrict the intermediate proposals to the vector with all entries 1/8.
    # Its probability mass conditional on the topology in this finite test is 1/2.
    scale = m * proposal**3 * (F(1, 8)**5)**(2 * power)
    for i, j in product(range(m), repeat=2):
        assert cubed[i][j] >= scale * hot[j] / m
        ratio = hot[i] * cold[j] / (hot[j] * cold[i])
        swap = min(1, ratio)
        assert hot[j] * cold[i] * swap == hot[i] * cold[j] * min(1, 1/ratio)
        # The old cold state is i. The first hot endpoint is j.
        assert min(row[j] for row in cubed) * swap >= scale * cold[j] / m
    # The second hot triple starts at the old cold state.
    for i, j, t in product(range(m), repeat=3):
        swap = min(1, hot[i] * cold[j] / (hot[j] * cold[i]))
        assert (scale * hot[j] / m * swap * cubed[i][t]
                >= scale**2 * cold[j] * hot[t] / m**2)


def main():
    assert len(TREES) == 15 and set(A).isdisjoint(B)
    assert all(quartet(A, leaf) != quartet(B, leaf) for leaf in LEAVES)
    for t in TREES:
        assert nni(t) == {u for u in TREES if set(u).intersection(t)}
        assert len(nni(t)) == 5
        near = {t}
        for _ in range(3):
            near = {v for u in near for v in nni(u)}
        assert near == set(TREES)
    values = list(map(probability, SPACE))
    assert min(values) > 0 and max(values) < 1
    scores = [s / max(values) for s in values]
    for power in range(3):
        check_chain(scores, power)
    print("Verified the topology tests, detailed balance and hot swap inequalities.")


if __name__ == "__main__":
    main()
