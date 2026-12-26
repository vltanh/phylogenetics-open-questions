"""Check allocation laws by labelled predictive enumeration and a semigroup identity."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

from verify import (backward, completion_law, normalized_cat_pattern, terminal_capacity,
                    terminal_occupied)


def as_partition(labels):
    blocks = defaultdict(list)
    for site, label in enumerate(labels):
        blocks[label].append(site)
    return tuple(sorted(map(tuple, blocks.values())))


def labelled_distribution(n, capacity, gamma):
    result = defaultdict(Q)
    for labels in product(range(capacity), repeat=n):
        counts = Counter()
        probability = Q(1)
        for size, label in enumerate(labels):
            probability *= (gamma + counts[label]) / (capacity * gamma + size)
            counts[label] += 1
        result[as_partition(labels)] += probability
    return dict(result)


def direct_occupied(n, target, gamma):
    result = {}
    for h, mass in target.items():
        selected = {part: p for part, p in labelled_distribution(n, h, gamma).items() if len(part) == h}
        normalizer = sum(selected.values())
        assert normalizer > 0
        result.update({part: mass * p / normalizer for part, p in selected.items()})
    return result


def direct_capacity(n, law, gamma):
    result = defaultdict(Q)
    for k, mass in law.items():
        for part, p in labelled_distribution(n, k, gamma).items():
            result[part] += mass * p
    return dict(result)


def conditional(law, outside, observed):
    fiber = {}
    for part, p in law.items():
        exterior = tuple(sorted(block for old in part
                                if (block := tuple(i for i in old if i in outside))))
        if exterior == observed:
            fiber[part] = p
    normalizer = sum(fiber.values())
    assert normalizer > 0
    return {part: p / normalizer for part, p in fiber.items()}


def test_clustering():
    n = 5
    for gamma in (Q(2, 7), Q(5, 3)):
        occupancy = {1: Q(2, 9), 3: Q(5, 9), 5: Q(2, 9)}
        capacity = {1: Q(1, 5), 3: Q(3, 5), 4: Q(1, 5)}
        models = ((direct_occupied(n, occupancy, gamma), terminal_occupied(n, gamma, occupancy)),
                  (direct_capacity(n, capacity, gamma), terminal_capacity(n, gamma, capacity)))
        for law, terminal in models:
            assert sum(law.values()) == 1
            table = backward(terminal, gamma)
            assert completion_law((), tuple(range(n)), gamma, table) == law
            for outside, exterior in (({0, 4}, ((0, 4),)), ({1, 3}, ((1,), (3,)))):
                direct = conditional(law, outside, exterior)
                for order in permutations(set(range(n)) - outside):
                    assert completion_law(exterior, order, gamma, table) == direct
        projected = defaultdict(Q)
        for part, p in models[1][0].items():
            key = tuple(sorted(group for block in part if (group := tuple(i for i in block if i < n - 1))))
            projected[key] += p
        assert projected == direct_capacity(n - 1, capacity, gamma)
        gap = labelled_distribution(n, max(capacity), gamma)
        assert gap[((0, 1, 2, 3, 4),)] > 0


def test_pruning():
    # The two branches combine through the same stationary reversible matrix.
    for profile in ((Q(1, 3), Q(2, 3)), (Q(1, 2), Q(1, 2))):
        scale = 1 - sum(x * x for x in profile)
        decay = prod(base ** int(Q(8) / scale) for base in (Q(4, 5), Q(7, 8)))
        patterns = list(product(range(len(profile)), repeat=2))
        for x, y in patterns:
            expected = profile[x] * (decay * (x == y) + (1 - decay) * profile[y])
            assert normalized_cat_pattern(profile, (x, y)) == expected
        assert sum(normalized_cat_pattern(profile, xy) for xy in patterns) == 1


if __name__ == '__main__':
    test_clustering()
    test_pruning()
    print('Independent labelled allocations, arbitrary update orders, and synthetic pruning agree')
