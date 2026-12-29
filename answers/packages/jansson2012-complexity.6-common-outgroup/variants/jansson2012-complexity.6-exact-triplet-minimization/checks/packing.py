"""Check components by enumerating cuts and test the work inequality."""
from itertools import combinations
from random import Random
from minis import aho_components, submasks


def work(n, triplets, cross_check=True):
    result = 0
    for s in range(1 << n):
        blocks = aho_components(s, triplets)
        if cross_check:
            active = [(x, y) for x, y, z in triplets if all(s >> i & 1 for i in (x, y, z))]
            closed = {a for a in submasks(s)
                      if all((a >> x & 1) == (a >> y & 1) for x, y in active)}
            merged = {sum(b for j, b in enumerate(blocks) if mask >> j & 1)
                      for mask in range(1 << len(blocks))}
            assert merged == closed and len(merged) == 1 << len(blocks)
        result += 1 << len(blocks)
    return result


def main():
    rng = Random(131641)
    for n in range(1, 13):
        for k in range(n // 3 + 1):
            triplets = [(i, i + 1, i + 2) for i in range(0, 3 * k, 3)]
            bound = 23**k * 3**(n - 3 * k)
            assert work(n, triplets, n <= 7) == bound
            if n >= 3:
                for _ in range(n):
                    triplets.append(tuple(rng.sample(range(n), 3)))
                assert work(n, triplets, n <= 7) <= bound
    labels = range(4)
    universe = [(x, y, z) for x, y in combinations(labels, 2) for z in labels if z not in (x, y)]
    for mask in range(1 << len(universe)):
        R = [t for i, t in enumerate(universe) if mask >> i & 1]
        cost = work(4, R)
        costs = [sum(1 << len(aho_components(u, R)) for u in submasks(s)) for s in range(16)]
        for a in range(1 << 4):
            for b in range(1 << 4):
                if a | b != 15:
                    continue
                assert cost <= costs[a] * costs[b]
    print("Cut characterization, work submultiplicativity and sharp packing examples passed.")


if __name__ == "__main__":
    main()
