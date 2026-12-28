"""Check relaxed RF bounds independently by enumerating families and decoders."""

from functools import reduce
from itertools import product
from operator import and_


def cost(q, assignment, decoder):
    return sum((row ^ decoder[u]).bit_count() for row, u in zip(q, assignment))


def votes(q, assignment, size):
    centers = []
    bound = 0
    for u in range(size):
        block = [row for row, v in zip(q, assignment) if u == v]
        center = 0
        for c in (1, 2, 4):
            yes = sum(bool(row & c) for row in block)
            no = len(block) - yes
            bound += min(yes, no)
            if yes > no:
                center |= c
        centers.append(center)
    return centers, bound


def check(q, size):
    common = reduce(and_, q, 7)
    assignments = list(product(range(size), repeat=len(q)))
    decoders = list(product(range(8), repeat=size))
    best = min(votes(q, a, size)[1] for a in assignments)
    attained = False
    for a in assignments:
        centers, bound = votes(q, a, size)
        assert cost(q, a, centers) == bound
        for f in decoders:
            loss = cost(q, a, f)
            omitted = sum((common & ~f[u]).bit_count() for u in a)
            assert bound + omitted <= loss
    for f in decoders:
        distances = [[(row ^ out).bit_count() for out in f] for row in q]
        error = sum(map(min, distances))
        assert best <= error
        if best == error:
            attained = True
            for row in distances:
                for u, d in enumerate(row):
                    if d == min(row):
                        assert common & ~f[u] == 0
    assert attained


if __name__ == "__main__":
    for m in range(4):
        for q in product(range(8), repeat=m):
            for size in (1, 2):
                check(q, size)
    print("RF voting, consensus omissions and tied nearest displays passed.")
