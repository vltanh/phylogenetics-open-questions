"""Enumerate loss-free histories and compute root costs from child supports."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial


@cache
def histories(tree, births):
    choices = set()
    if not births:
        choices.add(tree)
    else:
        for num in range(births):
            choices.update(product(histories(tree, num), histories(tree, births - num - 1)))
        if isinstance(tree, tuple):
            for num in range(births + 1):
                choices.update(product(histories(tree[0], num), histories(tree[1], births - num)))
    return choices


def graph(tree):
    neighbours = {}
    labels = {}

    def add(subtree):
        vertex = len(neighbours)
        neighbours[vertex] = set()
        if isinstance(subtree, str):
            labels[vertex] = subtree
        else:
            for child in subtree:
                connect(vertex, add(child))
        return vertex

    def connect(a, b):
        neighbours[a].add(b)
        neighbours[b].add(a)

    edge = tuple(map(add, tree))
    connect(*edge)
    return neighbours, labels, edge


def rooting(neighbours, labels, edge, minimum):
    children = {}

    def descend(v, parent):
        if v in labels:
            return {v}, {labels[v]}, 0
        x, y = edge if v is None else neighbours[v] - {parent}
        left, a, ca = descend(x, y if v is None else v)
        right, b, cb = descend(y, x if v is None else v)
        dup = bool(a & b)
        children[v] = left, right, dup
        cost = (1 + (not a <= b) + (not b <= a)) if dup else 0
        return left | right, a | b, ca + cb + cost

    _, _, cost = descend(None, None)

    if cost != minimum:
        return cost, set(), False

    def duplication(subset):
        hits = [dup for l, r, dup in children.values()
                if subset <= l | r and subset & l and subset & r]
        assert len(hits) == 1
        return hits[0]

    votes = set()
    pair_duplication = False
    copies = [[v for v, label in labels.items() if label == x] for x in "ABCD"]
    for q in product(*copies):
        leaves = set(q)
        if any(duplication(set(t)) for t in combinations(q, 3)):
            continue
        splits = {frozenset(labels[x] for x in side & leaves)
                  for l, r, _ in children.values() for side in (l, r)
                  if len(side & leaves) == 2}
        assert splits and splits <= {frozenset("AB"), frozenset("CD")}
        pair_duplication |= any(dup and len(leaves & (l | r)) == 2 and
                                bool(leaves & l) and bool(leaves & r)
                                for l, r, dup in children.values())
        votes.add(q)
    return cost, votes, pair_duplication


def check_sorted():
    saw_pair = saw_tie = False
    for species in (("D", ("C", ("A", "B"))), (("A", "B"), ("C", "D"))):
        for births in range(3):
            for tree in histories(species, births):
                neighbours, labels, root = graph(tree)
                best, expected, pair = rooting(neighbours, labels, root, births)
                assert best == births and expected
                saw_pair |= pair
                ties = 0
                for u, adj in neighbours.items():
                    for v in adj:
                        if u < v:
                            cost, admitted, _ = rooting(neighbours, labels, (u, v), births)
                            assert cost >= best
                            if cost == best:
                                assert admitted == expected
                                ties += 1
                assert ties
                saw_tie |= ties > 1
    assert saw_pair and saw_tie


def exp_upper(x, degree=12):
    """Taylor sum with a geometric majorant for the positive tail."""
    assert 0 <= x < 1
    return (sum(x ** i / factorial(i) for i in range(degree + 1))
            + x ** (degree + 1) / factorial(degree + 1) / (1 - x / (degree + 2)))


def check_bound():
    b = 4 * exp_upper(F(2, 5))
    moment = 32 * exp_upper(F(4, 5))
    rate = F(2, 5)
    c = 8192 + rate
    gap = 2 / c ** 2 + (2 * rate + rate ** 2) / c
    remainder = 1 - F(2, 1000) * (moment + b) - F(5025, 10000)
    assert remainder > 0 and (moment + 2 * b + 1) * 2 * b * gap < remainder ** 2
    t = 8 * F(28, 1000)
    assert 1 + t + t ** 2 / 2 + t ** 3 / 6 > F(5, 4)


if __name__ == "__main__":
    check_sorted()
    check_bound()
    print("Loss-free root ties, duplication pairs and rational example bounds passed.")
