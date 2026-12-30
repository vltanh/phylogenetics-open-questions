"""Test labelled laws by enumerating clusters and marginalizing directly."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import factorial

from independent import allocation_law, hierarchies, restrict, subsets


def split(tree, labels):
    if len(labels) == 1:
        return 1, 1
    left, right = (s for s in tree if labels - s in tree)
    assert left.isdisjoint(right) and left | right == labels
    return len(left), len(right)


def product_weight(tree, labels):
    a, b = split(tree, labels)
    return a * b


def check_product(labels):
    """For every inside and outside topology, count the joint mass in integer units."""
    n = len(labels)
    total = 1 if n == 1 else 2**n * factorial(n) // 8
    trees = hierarchies(labels)
    weights = {t: product_weight(t, labels) for t in trees}
    assert sum(weights.values()) == total and all(w > 0 for w in weights.values())
    joints = defaultdict(Counter)
    for t, w in weights.items():
        for c in t - {labels}:
            joints[c][restrict(t, c), restrict(t, labels - c)] += w
    for c in subsets(labels):
        if not c or c == labels:
            continue
        rest = labels - c
        s, k = len(rest), len(c)
        assert len(joints[c]) == len(hierarchies(c)) * len(hierarchies(rest))
        rate = F((s + 2*k - 1) * factorial(s), 2**(k - 1) * factorial(n))
        for (_, t), weight in joints[c].items():
            small = 1 if s == 1 else F(8 * product_weight(t, rest), 2**s * factorial(s))
            assert F(weight, total) == rate * small


@cache
def root_witness(a, b):
    n = a + b
    x, y, r = F(5, 16), F(11, 16), F(31744, 99935)
    count = lambda k: len(hierarchies(frozenset(range(k))))
    divided = (x**a * y**b + x**b * y**a) / (count(a) * count(b))
    return r * divided + (1 - r + r * (x**n + y**n)) / count(n)


@cache
def threshold(name, labels):
    if name == "root":
        if len(labels) == 1:
            law = Counter({frozenset({labels}): F(1)})
        else:
            law = Counter({t: root_witness(*split(t, labels)) for t in hierarchies(labels)})
    else:
        midpoint = allocation_law(labels, F(1, 2))
        comb = allocation_law(labels, F(0))
        law = Counter({t: (8 * w + 17 * comb[t]) / 25 for t, w in midpoint.items()})
    assert law.total() == 1 and all(w > 0 for w in law.values())
    return law


def check_threshold(name, n):
    labels = frozenset(range(n))
    law = threshold(name, labels)
    for s in range(1, n):
        rest = frozenset(range(s))
        c = labels - rest
        small = threshold(name, rest)
        marginal, joint = Counter(), Counter()
        for t, w in law.items():
            u = restrict(t, rest)
            marginal[u] += w
            if c in t:
                joint[u] += w
        assert marginal == small
        r = joint.total()
        assert r > 0
        ok = all(joint[u] == r * w for u, w in small.items())
        if n <= 6:
            assert ok
        if n == 7 and len(c) == 2:
            assert not ok
            if name == "bicomb":
                delta = sum(joint[u] - r * w for u, w in small.items()
                            if min(split(u, rest)) >= 2)
                assert delta == F(1, 875)


def main():
    for n in range(1, 8):
        check_product(frozenset(range(n)))
        for name in ("root", "bicomb"):
            check_threshold(name, n)
    assert root_witness(2, 2) == F(63, 790)
    print("Product probabilities, interior and exterior laws, and sharp cutoffs verified.")


if __name__ == "__main__":
    main()
