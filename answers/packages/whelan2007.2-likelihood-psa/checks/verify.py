"""Check insertion and reversible PSA on synthetic topologies in exact arithmetic."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import prod
from random import Random

from psa import (acceptance, adjacency, choices, global_proposal_probability,
                 growth_probability, histories, insert, labels,
                 plucking_probability, restrict, step, triple, uniform_weight)

PATTERNS = (
    (0, 0, 1, 1, 1, 0, 0),
    (0, 1, 0, 1, 0, 0, 1),
    (1, 1, 0, 0, 0, 1, 1),
)


@cache
def likelihood(tree):
    """Fixed two-state symmetric model, equal branches, uniform root."""
    graph = adjacency(tree)

    def message(pattern, node, parent, state):
        if node >= 0:
            return F(pattern[node] == state)
        return prod(
            F(3, 4) * message(pattern, other, node, state) +
            F(1, 4) * message(pattern, other, node, 1 - state)
            for other in graph[node] if other != parent
        )

    return prod((message(pattern, -1, None, 0) + message(pattern, -1, None, 1)) / 2
                for pattern in PATTERNS)


@cache
def guide(tree):
    return likelihood(tree) + F(1, 100)


@cache
def plucking_score(tree, leaf):
    """State-dependent weights on labelled tips, with a strict positive floor."""
    graph = adjacency(tree)
    parent, = graph[leaf]
    return 1 + sum(1 + other for other in graph[parent] if other >= 0 and other != leaf)


@cache
def all_trees(n):
    if n == 3:
        return (triple(range(3)),)
    return tuple(insert(tree, branch, n - 1) for tree in all_trees(n - 1) for branch in tree)


def verify_histories():
    checks = 0
    for n, count in ((3, 1), (4, 3), (5, 15), (6, 105), (7, 945)):
        trees = all_trees(n)
        assert len(set(trees)) == len(trees) == count
        orders = (list(range(3, n)), list(range(0, n - 3))[::-1])
        for tree in trees:
            for order in orders:
                prefix_expected = restrict(tree, set(range(n)) - set(order))
                recovered = tree
                for prefix, leaf, branch in histories(tree, order):
                    assert insert(prefix, branch, leaf) == recovered
                    recovered = prefix
                    checks += 1
                assert recovered == prefix_expected
                assert growth_probability(tree, order, uniform_weight) == F(1, count)
    return checks


def verify_local():
    trees = all_trees(5)
    no_plucking_violations = 0
    for count in (1, 2):
        for removed in permutations(range(5), count):
            for order in permutations(removed):
                remaining = set(range(5)) - set(removed)
                q = {x: growth_probability(x, order, guide) for x in trees}
                a = {x: plucking_probability(x, removed, plucking_score) for x in trees}
                for x in trees:
                    fiber = [y for y in trees if restrict(x, remaining) == restrict(y, remaining)]
                    assert sum(q[y] for y in fiber) == 1
                    for y in fiber:
                        forward, reverse = a[x] * q[y], a[y] * q[x]
                        assert (likelihood(x) * forward * acceptance(x, y, likelihood, forward, reverse)
                                == likelihood(y) * reverse * acceptance(y, x, likelihood, reverse, forward))
                        uncorrected_x = likelihood(x) * forward * acceptance(x, y, likelihood, q[y], q[x])
                        uncorrected_y = likelihood(y) * reverse * acceptance(y, x, likelihood, q[x], q[y])
                        no_plucking_violations += uncorrected_x != uncorrected_y
        for tree in trees:
            assert sum(plucking_probability(tree, removed, plucking_score)
                       for removed in permutations(range(5), count)) == 1
    assert no_plucking_violations > 0
    return no_plucking_violations


def verify_global():
    trees = all_trees(5)
    order = (3, 4)
    delta = F(1, 4)
    q = {tree: global_proposal_probability(tree, order, guide, delta) for tree in trees}
    total = sum(map(likelihood, trees))
    assert sum(q.values()) == 1
    floor = delta * total / (len(trees) * max(map(likelihood, trees)))
    ratios = {leaf: [] for leaf in order}
    for tree in trees:
        factors = []
        for prefix, leaf, _branch in histories(tree, order):
            _, weights = choices(prefix, leaf, guide)
            residual = sum(weights) / guide(prefix)
            ratios[leaf].append(residual)
            factors.append(residual)
        assert (likelihood(tree) / growth_probability(tree, order, guide)
                == likelihood(tree) / guide(tree) * guide(triple(range(3))) * prod(factors))
    terminal = [likelihood(t) / guide(t) for t in trees]
    residual_floor = min(terminal) / max(terminal) * prod(min(r) / max(r) for r in ratios.values())
    c = floor + (1 - delta) * residual_floor
    for tree in trees:
        guided = growth_probability(tree, order, guide)
        target = likelihood(tree) / total
        assert residual_floor * target <= guided <= target / residual_floor
    for x in trees:
        transitions = {y: q[y] * acceptance(x, y, likelihood, q[y], q[x]) for y in trees}
        assert sum(transitions.values()) <= 1
        transitions[x] += 1 - sum(transitions.values())
        for y in trees:
            assert transitions[y] >= c * likelihood(y) / total
    rng = Random(129)
    state = trees[0]
    states = set()
    for _ in range(2000):
        state = step(state, F(1, 3), plucking_score, guide, likelihood, F(1, 4), delta, rng)
        states.add(state)
    assert states == set(trees)
    return c


def verify_core():
    core_weights = {tree: F(i + 1) for i, tree in enumerate(all_trees(4))}
    mean = sum(core_weights.values()) / len(core_weights)

    def lookahead(tree):
        return mean if len(labels(tree)) == 3 else core_weights[restrict(tree, range(4))]

    order = (3, 4, 5, 6)
    normalizer = len(all_trees(7)) // len(core_weights) * sum(core_weights.values())
    for tree in all_trees(7):
        assert growth_probability(tree, order, lookahead) == lookahead(tree) / normalizer


if __name__ == "__main__":
    print(f"Verified {verify_histories()} insertion/deletion inverses in two label orders")
    print(f"Detected {verify_local()} auxiliary balance failures without the plucking ratio")
    print(f"Verified all 225 global minorization inequalities, certificate {float(verify_global()):.5f}")
    verify_core()
    print("Verified exact four-taxon-core sampling on all 945 seven-taxon topologies")
