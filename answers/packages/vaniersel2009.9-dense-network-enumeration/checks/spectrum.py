"""Compare cost slices with independent directed graph enumeration and direct ranks."""

from collections import Counter
from itertools import combinations, product
from random import Random

from enumerate_networks import dense_family
from exact import rank_two_three
from graphs import invariant, materialize, switched_mask
from verify import pack, rows


def read(n, obj):
    root, arcs = materialize(obj, range(n))
    cost = sum(d == 2 for d in Counter(v for u, v in arcs).values())
    key = invariant(n, root, arcs)
    return cost, key


def certify(n, cap, wanted, absent, counts=None):
    family = dense_family(range(n), cap, rows(n, wanted), rows(n, absent))
    parts = family.by_reticulations()
    assert family.count == sum(f.count for f in parts.values())
    if counts is not None:
        assert {k: f.count for k, f in parts.items()} == counts
    expected = Counter(read(n, x) for x in family)
    seen = set()
    for cost, group in parts.items():
        assert group.count > 0
        for i, x in enumerate(group):
            assert group.unrank(i) == x
            value, key = read(n, x)
            assert value == cost and key not in seen
            assert expected[value, key] == 1
            seen.add(key)
        for i in (-1, group.count):
            try:
                group.unrank(i)
            except IndexError:
                continue
            raise AssertionError("out-of-range rank accepted")
    assert family.count == len(seen)


def verify():
    oracle = rank_two_three(by_cost=True)
    for wanted, absent in product(range(1, 8), range(8)):
        counts = Counter()
        for (cost, mask), total in oracle.items():
            if mask & wanted == wanted and not mask & absent:
                counts[cost] += total
        certify(3, 2, wanted, absent, counts)
    for values in product(range(1, 8), repeat=4):
        certify(4, 1, pack(values), 0)
    certify(4, 2, pack([1]*4), 0)
    rng = Random(644)
    for n in (1, 2, 5, 6, 7):
        bits = pack([1 for _ in combinations(range(n), 3)])
        family = dense_family(range(n), 2, rows(n, bits))
        parts = family.by_reticulations()
        assert parts[0].count == 1
        assert sum(f.count for f in parts.values()) == family.count
        for cost, group in parts.items():
            assert cost <= 2*((n-1)//2)
            for j in (0, group.count//2, group.count-1, rng.randrange(group.count)):
                root, arcs = materialize(group.unrank(j), range(n))
                assert sum(d == 2 for d in Counter(v for _,v in arcs).values()) == cost
                assert switched_mask(n, root, arcs) & bits == bits
        print("caterpillar", n, {k: f.count for k, f in parts.items()})
    print("Signed DAG oracle, disjoint rank classes and mixed-radix decoding passed.")


if __name__ == "__main__":
    verify()
