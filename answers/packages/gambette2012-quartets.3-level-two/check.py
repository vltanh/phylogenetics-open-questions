"""Disjoint paths on the generator ports; labels hang by their own pendant edges."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations


def canonical(sides):
    return min(tuple(sorted(sides)), tuple(sorted(side[::-1] for side in sides)))


def arrangements(n):
    all_shapes = set()
    for p in permutations(range(n)):
        for i in range(n + 1):
            for j in range(i, n + 1):
                all_shapes.add(canonical((p[:i], p[i:j], p[j:])))
    return all_shapes


def paths(graph, start, end, blocked):
    if start == end:
        yield {end}
        return
    for nxt in graph[start] - blocked - {start}:
        for path in paths(graph, nxt, end, blocked | {start}):
            yield path | {start}


@lru_cache(None)
def four_port_score(sides):
    graph = defaultdict(set)
    for side in sides:
        path = (-1,) + side + (-2,)
        for a, b in zip(path, path[1:]):
            graph[a].add(b)
            graph[b].add(a)
    score = 0
    for bit, x in enumerate((1, 2, 3)):
        y, z = sorted({1, 2, 3} - {x})
        if any(next(paths(graph, y, z, used), None)
               for used in paths(graph, 0, x, {y, z})):
            score |= 1 << bit
    return score


def score(sides, four):
    ranks = {x: j for j, x in enumerate(four)}
    kept = tuple(tuple(ranks[x] for x in side if x in ranks) for side in sides)
    return four_port_score(canonical(kept))


def profile(sides):
    leaves = sorted(x for side in sides for x in side)
    return {four: score(sides, four) for four in combinations(leaves, 4)}


def accepts(sides, requested):
    return all(score(sides, four) & mask == mask for four, mask in requested.items())


def main():
    anchors = ((0, 1), (2, 3), (4, 5))
    requested = profile(anchors)
    assert sorted(requested.values()).count(7) == 12
    all_shapes = arrangements(6)
    assert {s for s in all_shapes if accepts(s, requested)} == {canonical(anchors)}
    template = ((0, 6, 1), (2, 3), (4, 5))
    seven = profile(template)
    allowed = []
    for i, side in enumerate(anchors):
        for j in range(3):
            candidate = list(anchors)
            candidate[i] = side[:j] + (6,) + side[j:]
            if accepts(candidate, seven):
                allowed.append(tuple(candidate))
    assert allowed == [template]

    variables = (6, 7, 8, 9)
    # Check all constraints imposed independently of Q for each possible order.
    possible = set()
    qcirc = set()
    for p in permutations(variables):
        sides = ((0,) + p + (1,), (2, 3), (4, 5))
        assert accepts(sides, requested)
        for x in variables:
            assert accepts(sides, profile(((0, x, 1), (2, 3), (4, 5))))
        for x, y in combinations(variables, 2):
            assert score(sides, (x, 2, y, 4)) & 1
        possible.add(score(sides, variables))
        # The two opposite locations in a circle define the unique crossing.
        partner = p[(p.index(variables[0]) + 2) % 4]
        qcirc.add(7 ^ (1 << (variables.index(partner)-1)))
    for requested_mask in range(8):
        assert any(m & requested_mask == requested_mask for m in possible) == any(
            m & requested_mask == requested_mask for m in qcirc)
    print(len(all_shapes), "six-label thetas, 9 insertions, 24 variable orders, 8 QCIRC tables passed")


if __name__ == "__main__":
    main()
