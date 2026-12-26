"""Check the reduction with a connected-subset recurrence for the optimum."""

from functools import cache
from itertools import combinations
from math import isqrt
from random import Random

from scan import canonical_parent, scan_order


def components(part, arcs):
    unseen = set(part)
    while unseen:
        found = {unseen.pop()}
        while True:
            reached = {y for x, y in arcs if x in found and y in unseen}
            reached.update(x for x, y in arcs if y in found and x in unseen)
            if not reached:
                break
            found.update(reached)
            unseen.difference_update(reached)
        yield frozenset(found)


def boundary(part, arcs):
    return sum(tail not in part and head in part for tail, head in arcs)


def sources(part, arcs):
    return part - {head for tail, head in arcs if tail in part}


def scan_optimum(vertices, arcs):
    @cache
    def optimum(part):
        return min(max(boundary(part, arcs),
                       max((optimum(child) for child in components(part - {root}, arcs)),
                           default=0))
                   for root in sources(part, arcs))

    return optimum(vertices)


def storage_optimum_order(vertices, arcs):
    @cache
    def optimum(part):
        if not part:
            return 0, ()
        cost = boundary(part, arcs)
        candidates = []
        for v in sources(part, arcs):
            remainder, order = optimum(part - {v})
            candidates.append((max(cost, remainder), (v, *order)))
        return min(candidates)

    return optimum(vertices)[1]


def independently_measure(arcs, parent):
    assert sum(v is None for v in parent.values()) == 1
    ancestors = {}
    for v in parent:
        path = {v}
        u = parent[v]
        while u is not None:
            assert u not in path
            path.add(u)
            u = parent[u]
        ancestors[v] = path
    assert all(u != v and u in ancestors[v] for u, v in arcs)
    parts = ({v for v in parent if u in ancestors[v]} for u in parent)
    widths = []
    for part in parts:
        assert list(components(part, arcs)) == [part]
        widths.append(boundary(part, arcs))
    return max(widths)


def check_small_graphs():
    rng = Random(4159)
    for n in range(1, 9):
        for _ in range(16):
            order = rng.sample(range(n), n)
            mandatory = {(rng.choice(order[:i]), order[i]) for i in range(1, n)}
            optional = {(u, v) for u, v in combinations(order, 2) if rng.random() < .23}
            arcs = tuple(sorted(mandatory | optional))
            vertices = frozenset(order)
            k = scan_optimum(vertices, arcs)
            result = scan_order(vertices, arcs, storage_optimum_order)
            width = independently_measure(arcs, canonical_parent(arcs, result))
            d = max(sum(u == v for u, _ in arcs) for v in vertices)
            log = n.bit_length() - 1
            assert k <= width <= k * (1 + (1 + min(d, isqrt(n) + 1)) * log)


def check_inputs():
    vertices = frozenset(range(1100))
    arcs = tuple((i, i + 1) for i in range(len(vertices) - 1))
    assert scan_order(vertices, arcs, lambda part, _: sorted(part)) == list(range(len(vertices)))
    for vertices, arcs in (
        ({0, 1}, ((0, 1), (0, 1))),
        ({0, 1, 2, 3}, ((0, 1), (2, 3), (3, 2))),
        ({0, 1}, ((0, 2),)),
    ):
        try:
            scan_order(vertices, arcs, lambda part, _: sorted(part))
        except ValueError:
            pass
        else:
            raise AssertionError("Expected invalid input to be rejected")


if __name__ == "__main__":
    check_small_graphs()
    check_inputs()
    print("Independent subtree and storage oracles and input checks passed.")
