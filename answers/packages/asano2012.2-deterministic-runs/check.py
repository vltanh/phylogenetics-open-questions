from collections import Counter
from fractions import Fraction
from itertools import permutations
from random import Random
from distance import distance, moment_rows, runs
from direct import direct_distance


def oracle(network):
    children, labels = network
    profiles = {}
    for v in reversed(range(len(children))):
        profiles[v] = (frozenset([labels[v]]) if v in labels
                       else frozenset().union(*(profiles[w] for w in children[v])))
    return Counter(profiles.values())


def random_network(rng):
    size = rng.randint(2, 24)
    children = [[] for _ in range(size)]
    for w in range(1, size):
        children[rng.randrange(w)].append(w)
    for w in range(1, size):
        if rng.random() < .25:
            parent = rng.randrange(w)
            if w not in children[parent]:
                children[parent].append(w)
    sinks = [v for v, row in enumerate(children) if not row]
    return children, dict(zip(sinks, rng.sample(range(30), len(sinks))))


def main():
    comparisons = 0
    for n in range(1, 7):
        ranks = dict(enumerate(range(n)))
        source = {mask: runs((x, x+1) for x in range(n) if mask >> x & 1)
                  for mask in range(1 << n)}
        for limit in range(1, (n+1)//2 + 1):
            restricted = [(mask, row) for mask, row in source.items() if len(row) <= limit]
            signatures = moment_rows(range(n), [row for _, row in restricted], ranks, 2*limit)
            lookup = {key: mask for (mask, _), key in zip(restricted, signatures)}
            assert len(lookup) == len(restricted)
            for order in permutations(range(n)):
                masks = list(source)
                rows = [runs((i, i+1) for i, x in enumerate(order) if mask >> x & 1)
                        for mask in masks]
                for mask, key in zip(masks, moment_rows(order, rows, ranks, 2*limit)):
                    expected = mask if len(source[mask]) <= limit else None
                    assert lookup.get(key) == expected
                    comparisons += 1
    rng = Random(344)
    for _ in range(1500):
        first, second = random_network(rng), random_network(rng)
        a, b = oracle(first), oracle(second)
        expected = Fraction(sum((a-b).values()) + sum((b-a).values()), 2)
        assert distance(first, second) == distance(second, first) == expected
        assert distance(first, first) == 0
        assert direct_distance(first, second) == direct_distance(second, first) == expected
    print(f"{comparisons} cross-order signatures, 1500 network pairs passed")


if __name__ == "__main__":
    main()
