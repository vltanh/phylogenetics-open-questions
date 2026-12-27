"""Exhaustive tests of ranked transfer selection including interacting transfers."""

from itertools import combinations, product

from augment import augment, candidates, choose, place
from network import Network, alignment
from solve import exact


def matchings(edges, budget):
    for k in range(min(budget, len(edges)) + 1):
        for es in combinations(edges, k):
            if len({v for e in es for v in e}) == 2 * k:
                yield es


def check(tree, rank, data, blocks, budget):
    out = augment(tree, rank, data, blocks, budget)
    assert len(out.pairs) <= budget
    parts = [data.take(b) for b in blocks]
    for part, witness in zip(parts, out.witnesses):
        witness.check(out.placement.net, out.placement.lift(part))
        assert sum(witness.bits) <= 1
    limit = sum(out.base)
    for es in matchings(candidates(tree, rank), budget):
        placed = place(tree, rank, es)
        assert placed.net.level <= budget
        cost = 0
        full = 0
        for i, b in enumerate(parts):
            raw = placed.score(b).cost
            assert raw == out.base[i]
            optimum = min([raw] + [placed.score(b, [e]).cost for e in es])
            assert raw - optimum == max([0] + [out.gains[e][i] for e in es])
            cost += optimum
            shared = exact(placed.net, placed.lift(b)).cost
            assert shared <= optimum
            full += shared
        assert out.lower <= full
        limit = min(limit, cost)
    assert limit <= out.cost <= sum(out.base)
    assert sum(out.base) - limit <= 3 * (sum(out.base) - out.cost)
    if budget <= 1:
        assert out.cost == limit
    return out


def main():
    tree = Network([(), (0,), (0,), (1,), (1,), (2,), (2,), (3,), (3,), (5,), (5,)])
    rank = [0, 1, 2, 3, 7, 4, 7, 7, 7, 7, 7]
    tips = sorted(tree.tips)
    data = alignment(tree, 2, dict(zip(tips, zip((0, 0, 1, 1, 0, 0),
                                                (0, 0, 1, 1, 0, 1)))))
    result = check(tree, rank, data, [[0, 1]], 2)
    assert not result.pairs and result.cost == 3
    both = place(tree, rank, [(3, 5), (4, 9)])
    assert both.score(data, both.recipients).cost == exact(both.net, both.lift(data)).cost == 2
    check(tree, rank, data, [[1], [0]], 2)
    check(tree, rank, data, [[0, 1]], 0)
    masked = alignment(tree, 3, {v: [v % 3, None, (0, v % 3), v % 2] for v in tips},
                       weights=[0, 3, 9, 2**40])
    for k in (1, 2):
        check(tree, rank, masked, [[0, 2], [], [3, 1]], k)
    small = Network([(), (0,), (0,), (1,), (1,), (2,), (2,)])
    for values in product(range(2), repeat=4):
        data = alignment(small, 2, {v: [a] for v, a in zip(sorted(small.tips), values)})
        check(small, [0, 1, 2, 3, 3, 3, 3], data, [[0]], 2)
    solo = Network([()])
    check(solo, [0], alignment(solo, 1, {0: []}), [], 10**12)
    table = {(0, 1): (1, 0, 0), (0, 2): (0, 1, 0),
             (1, 3): (0, 0, 1), (4, 5): (1, 0, 0)}
    assert sum(choose(table, 3, 3)[1]) == 1
    assert sum(choose(dict(list(table.items())[1:]), 3, 3)[1]) == 3
    print("Transfer clocks, block gains, savings bound and joint-display example verified.")


if __name__ == "__main__":
    main()
