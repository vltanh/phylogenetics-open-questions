"""Check complete SPR optimization by explicit graph moves and state assignments."""

from itertools import product
from random import Random

from verify import Column, all_trees, nearest_improving_step


def edge_set(tree):
    return {frozenset((u, v)) for u, adjacent in tree.items() for v in adjacent}


def component(edges, vertex):
    current = {vertex}
    while True:
        expanded = current.union(*(edge for edge in edges if edge & current))
        if expanded == current:
            return current
        current = expanded


def topology(edges, n):
    leaves = set(range(n))
    parts = []
    for e in edges:
        side = component(edges - {e}, next(iter(e))) & leaves
        other = leaves - side
        if min(len(side), len(other)) >= 2:
            parts.append(frozenset(side if 0 in side else other))
    return frozenset(parts)


def explicit_neighbors(initial):
    for u, v in (pair for e in initial for pair in (tuple(e), tuple(reversed(tuple(e))))):
        cut_edge = frozenset((u, v))
        remaining = initial - {cut_edge}
        pruned = component(remaining, u)
        incident = {e for e in remaining if v in e}
        if not incident:
            continue
        home = frozenset(set.union(*(set(e) for e in incident)) - {v})
        reduced = remaining - incident | {home}
        for destination in reduced:
            if destination & pruned or destination == home:
                continue
            yield reduced - {destination} | {cut_edge} | {
                frozenset((v, vertex)) for vertex in destination
            }


def exact_score(edges, columns, q, n):
    internal = sorted(set.union(*(set(e) for e in edges)) - set(range(n)))
    vertex_states = (dict(zip(internal, states)) for states in product(range(q), repeat=len(internal)))
    totals = [None] * len(columns)
    for states in vertex_states:
        changes = 0
        leaf_parents = {}
        for u, v in (sorted(e) for e in edges):
            if u >= n:
                changes += states[u] != states[v]
            else:
                leaf_parents[u] = states[v]
        for i, column in enumerate(columns):
            cost = changes + sum(
                not (column.allowed[leaf] & (1 << parent))
                for leaf, parent in leaf_parents.items()
            )
            if totals[i] is None or cost < totals[i]:
                totals[i] = cost
    return sum(score * column.weight for score, column in zip(totals, columns))


def check_step(tree, guide, columns, q, n, diversify):
    initial, reference = edge_set(tree), edge_set(guide)
    tree_splits, guide_splits = topology(initial, n), topology(reference, n)
    current, old_guide = exact_score(initial, columns, q, n), len(tree_splits - guide_splits)
    competitors = {}
    for candidate in explicit_neighbors(initial):
        splits = topology(candidate, n)
        if splits in competitors:
            continue
        radius = len(tree_splits - splits)
        distance = len(guide_splits - splits)
        score = exact_score(candidate, columns, q, n)
        if score < current:
            competitors[splits] = ((0, radius, score, distance), (radius, score, distance))
        elif diversify and score == current and distance > old_guide:
            competitors[splits] = ((1, -distance, radius, score), (radius, score, distance))
    actual = nearest_improving_step(tree, columns, q, guide, diversify=diversify)
    if not competitors:
        assert actual is None
        return
    assert actual is not None
    moved, row = actual
    key, values = competitors[topology(edge_set(moved), n)]
    assert key == min(entry[0] for entry in competitors.values())
    assert values == (row.radius, row.score, row.guide_distance)


def main():
    rng = Random(1726)
    for n in (4, 5, 6):
        trees = list(all_trees(n))
        for _ in range(4):
            tree, guide = rng.sample(trees, 2)
            columns = tuple(Column(tuple(rng.randrange(1, 8) for _ in range(n)),
                                   rng.randrange(4)) for _ in range(5))
            check_step(tree, guide, columns, 3, n, False)
            check_step(tree, guide, columns, 3, n, True)
            check_step(tree, guide, (), 3, n, True)
            assert nearest_improving_step(tree, (), 3) is None
    print("PASS: exhaustive attachment-state costs, SPR moves and selection keys")


if __name__ == "__main__":
    main()
