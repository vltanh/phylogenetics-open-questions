"""Independent brute-force checks of the missing-locus-color algorithm."""

from itertools import product
import json
import random
from solver import solve, check_witness, hall_defect, _representatives


def brute(n, loci, q, lists=None):
    if lists is None:
        lists = [(1 << q) - 1] * n
    for colors in product(range(q), repeat=n):
        if set(colors) != set(range(q)):
            continue
        if not all(lists[x] & (1 << colors[x]) for x in range(n)):
            continue
        if all(len({colors[x] for x in e}) < q for e in loci):
            return colors
    return None


def verify_case(n, loci, q, lists=None):
    a = solve(n, loci, q, lists)
    b = brute(n, loci, q, lists)
    assert (a is None) == (b is None), (n, loci, q, lists, a, b)
    if a is not None:
        assert check_witness(n, loci, a, q, lists)


def main():
    counts = {}
    for n, k, q in [(3, 2, 3), (4, 3, 3), (5, 2, 4), (6, 2, 4)]:
        subsets = [tuple(i for i in range(n) if mask & (1 << i))
                   for mask in range(1 << n)]
        count = 0
        for indices in product(range(1 << n), repeat=k):
            verify_case(n, [subsets[i] for i in indices], q)
            count += 1
        counts[f"all-incidences-n{n}-k{k}-q{q}"] = count
    count = 0
    for masks in product(range(8), repeat=4):
        verify_case(4, [(0, 1), (1, 2, 3)], 3, masks)
        count += 1
    counts["all-list-assignments-n4-q3"] = count
    rng = random.Random(20261129)
    for _ in range(500):
        n, k, q = rng.randrange(1, 8), rng.randrange(0, 6), rng.randrange(1, 5)
        loci = [tuple(x for x in range(n) if rng.randrange(2)) for _ in range(k)]
        lists = [rng.randrange(1 << q) for _ in range(n)]
        verify_case(n, loci, q, lists)
    counts["seeded-list-instances"] = 500
    for n, q in [(0, 1), (0, 4), (3, 4), (1, 1), (4, 4)]:
        verify_case(n, [], q)
        verify_case(n, [tuple(range(n))], q)
    counts["boundary-cases"] = 10
    count = 0
    for masks in product(range(1, 8), repeat=4):
        assert (_representatives(masks, 3) is None) == bool(hall_defect(masks, 3))
        count += 1
    counts["matching-versus-all-Hall-subsets"] = count
    print(json.dumps({"status": "passed", "cases": counts,
                      "total": sum(counts.values())}, indent=2))


if __name__ == "__main__":
    main()
