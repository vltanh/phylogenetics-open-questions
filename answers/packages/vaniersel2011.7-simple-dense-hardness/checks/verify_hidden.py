"""Compare reconstruction, multiplicity, distance and optimum with exhaustive tree lists."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

from hidden import decode, explanations, recover, simple_optimum
from reduce import graft, hybrid, node, shared_proper, triplets
from verify import trees


def certify(X, expected):
    for rows, number in expected.items():
        pair, flips = decode(X, rows)
        a, b = pair
        assert frozenset(triplets(a) | triplets(b)) == rows
        assert explanations(X, rows) == number
        if not shared_proper(a, b):
            assert number == flips == 1
            assert len(rows) - comb(len(X), 3) >= comb(len(X) - 1, 2)
            assert simple_optimum(X, rows)[0] == hybrid(a, b)


def dense(X):
    cells = [
        [tuple(sorted(set(group) - {x})) + (x,) for x in group]
        for group in combinations(sorted(X), 3)
    ]
    for masks in product(range(1, 8), repeat=len(cells)):
        yield frozenset(
            z
            for mask, cell in zip(masks, cells)
            for k, z in enumerate(cell)
            if mask >> k & 1
        )


def run():
    rng = Random(671)
    for n in (3, 4, 5):
        X = set(range(n))
        profiles = [triplets(t) for t in trees(X)]
        expected = Counter(
            frozenset(a | b) for a, b in combinations_with_replacement(profiles, 2)
        )
        certify(X, expected)
        if n <= 4:
            for rows in dense(X):
                assert (recover(X, rows) is not None) == (rows in expected)
        else:
            for _ in range(2000):
                rows = rng.choice(profiles) | rng.choice(profiles)
                t = rng.sample(sorted(X), 3)
                p = (*sorted(t[:2]), t[-1])
                changed = frozenset(rows ^ {p})
                assert explanations(X, changed) == expected[changed]
        print(f"All pairs and multiplicities on {n} labels passed")
    for n in range(3, 19):
        t = 0
        for i in range(1, n - 1):
            t = node(t, i)
        a = node(t, n - 1)
        b = graft(t, 0, node(0, n - 1))
        rows = triplets(a) | triplets(b)
        assert not shared_proper(a, b)
        assert len(rows) - comb(n, 3) == comb(n - 1, 2)
        assert explanations(set(range(n)), rows) == 1
    x = node(node(0, 1), 2)
    y = node(0, node(1, 2))
    u = node(node(3, 4), 5)
    v = node(3, node(4, 5))
    rows = triplets(node(x, u)) | triplets(node(y, v))
    assert explanations(set(range(6)), rows) == 2
    print("Equality family and independent flips passed")


if __name__ == "__main__":
    run()
