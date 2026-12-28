"""Check the packing reduction with degree-derived supports and independent block searches."""

from collections import Counter
from itertools import product
from random import Random

from verify import adjacency, blocks, reach
from bin_packing import assignments, construct


def check_input(g):
    arcs = g.arcs
    vertices = {v for edge in arcs for v in edge}
    assert all(u < v for u, v in arcs)
    assert vertices == set(range(len(vertices)))
    indeg = Counter(v for _, v in arcs)
    outdeg = Counter(u for u, _ in arcs)
    selector = [1] + [1, -1, 1, -1]*(g.bins - 2) + [1, -1]
    stage = [1] + [1, 1, -1, -1]*2 + [-1]
    trace = [2] + [1]*(2*g.bins - 2)
    for weight in g.weights:
        trace.extend(selector + stage*(weight-1) + selector + [-1, -1])
    trace.extend([-1]*(2*g.bins))
    assert trace == [outdeg[x] - indeg[x] for x in range(len(vertices))]
    active = 0
    for x in range(len(vertices)):
        degree = indeg[x], outdeg[x]
        assert degree == (0, 2) if x == 0 else degree in {(1, 0), (1, 2), (2, 1)}
        active += outdeg[x] - indeg[x]
        assert 0 <= active <= 2*g.bins + 4
    assert active == 0
    tokens = [v for unit in g.tokens for v in unit]
    assert len(tokens) == len(set(tokens))
    assert tuple(map(len, g.tokens)) == g.weights
    optional = {(u, v) for u, v in arcs if outdeg[u] == 2 and indeg[v] == 2}
    assert optional == {e for pair in g.choices for e in pair}
    return vertices, optional


def all_supports(arcs, optional):
    """Use only the in- and out-degree conditions, without operational choices."""
    tails = {u for u, _ in arcs}
    heads = {v for _, v in arcs}
    for mask in product((0, 1), repeat=len(optional)):
        chosen = arcs.difference(e for e, bit in zip(optional, mask) if bit)
        if {u for u, _ in chosen} == tails and {v for _, v in chosen} == heads:
            yield chosen


def inspect(g, vertices, arcs, assignment=None):
    assert arcs <= g.arcs
    assert {u for u, _ in g.arcs} == {u for u, _ in arcs}
    assert {v for _, v in g.arcs} == {v for _, v in arcs}
    indeg = Counter(v for _, v in arcs)
    retics = {v for v in vertices if indeg[v] == 2}
    assert {t for group in g.tokens for t in group} <= retics
    parts = blocks(sorted(vertices), arcs)
    level = max(len(retics & part) for part in parts)
    for side in (0, 1):
        origins = g.trace(arcs, side)
        assert g.load(origins) <= level
        if assignment is not None:
            assert assignment == origins and g.load(assignment) == level
    left = g.trace(arcs)
    for j, b in enumerate(left):
        containing = [part for part in parts if {g.gates[b], g.first[b]} <= part]
        assert len(containing) == 1 and set(g.tokens[j]) <= containing[0]
    if assignment is not None:
        graph = adjacency(vertices, arcs)
        for j, b in enumerate(assignment):
            reachable = reach(graph, g.tokens[j][0], g.gates[b])
            assert all(assignment[i] == b or not reachable.intersection(tokens)
                       for i, tokens in enumerate(g.tokens))
    return level


def main():
    rng = Random(182429)
    for bins, sizes in ((2, (1,)), (2, (2,)), (2, (2, 1)), (2, (1, 1, 1)),
                        (3, (1,)), (3, (2,)), (3, (1, 1)), (4, (1,))):
        g = construct(sizes, bins)
        vertices, optional = check_input(g)
        optimum = min(inspect(g, vertices, arcs) for arcs in all_supports(g.arcs, optional))
        assert optimum == min(map(g.load, assignments(g)))
        for assignment in assignments(g):
            inspect(g, vertices, g.lift(assignment), assignment)
    for bins in (2, 3, 5, 13):
        for _ in range(12):
            sizes = tuple(rng.randrange(1, 8) for _ in range(rng.randrange(2, 9)))
            g = construct(sizes, bins)
            vertices, _ = check_input(g)
            for _ in range(6):
                a = tuple(rng.randrange(bins) for _ in sizes)
                inspect(g, vertices, g.lift(a), a)
                inspect(g, vertices, g.support(rng.randrange(3) for _ in g.choices))
            inspect(g, vertices, g.arcs)
    print("Packing costs, rail blocks, topological cuts and lifted supports agree.")


if __name__ == "__main__":
    main()
