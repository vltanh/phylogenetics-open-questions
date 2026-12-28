"""Check topology restriction by split intersection and replay exact sampler decisions."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from unittest.mock import patch

import psa
from verify import all_trees


@cache
def rooted_families(labels):
    if len(labels) == 1:
        return (frozenset({labels}),)
    anchor, *rest = sorted(labels)
    families = []
    for size in range(len(rest)):
        for subset in combinations(rest, size):
            left = frozenset((anchor, *subset))
            right = labels - left
            for a in rooted_families(left):
                for b in rooted_families(right):
                    families.append(a | b | {labels})
    return tuple(families)


def oriented_splits(tree, anchor):
    graph = defaultdict(list)
    for a, b in tree:
        graph[a].append(b)
        graph[b].append(a)
    result = set()

    def visit(v, parent):
        if v >= 0:
            side = frozenset({v})
        else:
            side = frozenset().union(*(visit(u, v) for u in graph[v] if u != parent))
        result.add(side)
        return side

    visit(graph[anchor][0], anchor)
    return frozenset(result)


def check_topologies():
    for n in range(3, 8):
        states = all_trees(n)
        full = frozenset(range(n))
        reference = rooted_families(full - {0})
        assert len(reference) == len(set(reference)) == len(states)
        assert {oriented_splits(tree, 0) for tree in states} == set(reference)
        for tree in states:
            original = oriented_splits(tree, 0)
            for size in range(3, n):
                for labels in combinations(range(n), size):
                    allowed = frozenset(labels)
                    anchor = labels[0]
                    projected = set()
                    for side in original:
                        restricted = side & allowed
                        other = allowed - side
                        if restricted and other:
                            projected.add(other if anchor in restricted else restricted)
                    assert oriented_splits(psa.restrict(tree, labels), anchor) == projected


class MissingDecision(Exception):
    def __init__(self, choices):
        self.choices = choices


class Decisions:
    def __init__(self, known):
        self.known = iter(known)

    def choose(self, items, weights):
        choices = [(item, Fraction(weight)) for item, weight in zip(items, weights, strict=True)
                   if weight > 0]
        if len(choices) == 1:
            return choices[0][0]
        try:
            return next(self.known)
        except StopIteration as exc:
            normalizer = sum(weight for _, weight in choices)
            raise MissingDecision([(item, weight / normalizer) for item, weight in choices]) from exc

    def choice(self, items):
        return self.choose(items, [1] * len(items))

    @staticmethod
    def shuffle(items):
        assert len(items) <= 1


def exact_output(run):
    results = defaultdict(Fraction)

    def visit(decisions, mass):
        rng = Decisions(decisions)
        try:
            with patch.object(psa, "weighted_choice", lambda items, weights, _: rng.choose(items, weights)):
                terminal = run(rng)
        except MissingDecision as branch:
            for decision, probability in branch.choices:
                visit((*decisions, decision), mass * probability)
        else:
            results[terminal] += mass

    visit((), Fraction(1))
    assert sum(results.values()) == 1
    return results


def check_kernel():
    trees = all_trees(4)
    scores = dict(zip(trees, (2, 3, 7), strict=True))
    target = scores.__getitem__
    π = {t: Fraction(target(t), sum(scores.values())) for t in trees}

    def pluck_score(t, leaf):
        pairs = oriented_splits(t, 0)
        return 1 + sum(sum(side) for side in pairs if len(side) == 2 and leaf in side)

    for γ, δ in ((Fraction(1, 4), Fraction(2, 3)), (Fraction(1), Fraction(1))):
        P = {t: exact_output(lambda rng: psa.step(t, Fraction(2, 5), pluck_score, target,
                                                   target, γ, δ, rng)) for t in trees}
        c_guide = 1
        c = γ * ((1 - δ) * c_guide + δ * Fraction(sum(scores.values()),
                                                   len(trees) * max(scores.values())))
        assert all(0 < c * π[y] <= P[x][y] for x in trees for y in trees)
        assert all(π[x] * P[x][y] == π[y] * P[y][x] for x in trees for y in trees)
        for start in trees:
            mass = {t: Fraction(t == start) for t in trees}
            for k in range(8):
                assert sum(abs(mass[t] - π[t]) for t in trees) / 2 <= (1 - c) ** k
                mass = {y: sum(mass[x] * P[x][y] for x in trees) for y in trees}


if __name__ == "__main__":
    check_topologies()
    check_kernel()
    print("PASS: independent hierarchy census, split-intersection restriction, and exact sampler transitions")
