"""Replay finite score and Fitch-set identities in the common-refinement proof."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product

ZERO, ONE, BOTH = 1, 2, 3


def fitch(left, right):
    return left & right or left | right


@cache
def rooted_shapes(labels):
    if len(labels) == 1:
        return labels
    first, *tail = labels
    choices = []
    for size in range(len(tail)):
        for subset in combinations(tail, size):
            left = (first, *subset)
            right = tuple(leaf for leaf in tail if leaf not in subset)
            choices.extend(product(rooted_shapes(left), rooted_shapes(right)))
    return tuple(choices)


def fitch_set(shape, messages):
    if isinstance(shape, int):
        return messages[shape]
    return fitch(fitch_set(shape[0], messages), fitch_set(shape[1], messages))


def check_single_anomalies():
    cases = 0
    for n in range(2, 8):
        for shape in rooted_shapes(tuple(range(n))):
            for bad_leaf, bad_set in product(range(n), (ONE, BOTH)):
                messages = [ZERO] * n
                messages[bad_leaf] = bad_set
                expected = BOTH if bad_set == ONE and bad_leaf in shape else ZERO
                assert fitch_set(shape, messages) == expected
                cases += 1
    return cases


def adjacency(edges):
    result = defaultdict(list)
    for u, v in edges:
        result[u].append(v)
        result[v].append(u)
    return result


def sankoff_root(graph, root, incoming, permitted):
    """Return both constrained root costs in an unrooted tree or cut component."""
    children = [sankoff_root(graph, node, root, permitted)
                for node in graph[root] if node != incoming]
    mask = permitted.get(root, BOTH)
    return tuple(
        (len(graph) + 1 if not mask & (1 << state) else 0)
        + sum(min(left + state, right + 1 - state) for left, right in children)
        for state in range(2)
    )


def rooted_site(graph, root, switch):
    labels = {}

    def visit(vertex, parent, state):
        labels[vertex] = state
        for child in graph[vertex]:
            if child != parent:
                flip = tuple(sorted((vertex, child))) in switch
                visit(child, vertex, ONE if (state == ONE) ^ flip else ZERO)

    visit(root, None, ZERO)
    return labels


def core_score(full, core, leaf_states, root):
    core_edges = [(u, v) for u in core for v in full[u]
                  if v not in core or u < v]
    permitted = {}
    fringe_cost = 0
    for u, v in core_edges:
        if v in core:
            continue
        costs = sankoff_root(full, v, u, leaf_states)
        minimum = min(costs)
        fringe_cost += minimum
        permitted[v] = sum(1 << i for i, cost in enumerate(costs) if cost == minimum)
    return fringe_cost + min(sankoff_root(adjacency(core_edges), root, None, permitted))


def six_leaf_scores():
    left = ((0, 6), (1, 6), (6, 7), (2, 7))
    right = ((3, 9), (4, 9), (8, 9), (5, 8))
    left_rival = ((0, 6), (2, 6), (6, 7), (1, 7))
    right_rival = ((3, 9), (5, 9), (8, 9), (4, 8))
    bridge = ((7, 8),)
    source = left + bridge + right
    variants = tuple(map(adjacency, (source, left_rival + bridge + right,
                                     left_rival + bridge + right_rival)))
    comparison = (({6, 7}, 7), ({8, 9}, 8))
    p = Fraction(1, 240 * 4**4)
    total = [Fraction(), Fraction()]
    cases = 0

    for flips in product((False, True), repeat=len(source)):
        switch = {edge for edge, flip in zip(source, flips) if flip}
        pattern = rooted_site(variants[0], 7, switch)
        site = {leaf: pattern[leaf] for leaf in range(6)}
        scores = [min(sankoff_root(tree, 7, None, site)) for tree in variants]
        for i, (core, root) in enumerate(comparison):
            before = core_score(variants[i], core, site, root)
            after = core_score(variants[i + 1], core, site, root)
            assert (before, after) == (scores[i], scores[i + 1])
        weight = p**len(switch) * (1-p)**(len(source)-len(switch))
        for i in range(2):
            total[i] += weight * (scores[i+1] - scores[i])
        cases += 1

    assert all(gap >= p / 2 for gap in total)
    assert sum(total) >= p
    return cases, total


def gadget_pair(m):
    """Replace m leaves of a binary caterpillar by four-leaf gadgets."""
    scaffold_size = max(4, m + 2)
    scaffold = list(range(scaffold_size, 2 * scaffold_size - 2))
    edges = list(zip(scaffold, scaffold[1:]))
    edges += [(0, scaffold[0]), (1, scaffold[0])]
    edges += [(scaffold_size-2, scaffold[-1]), (scaffold_size-1, scaffold[-1])]
    edges += [(i, scaffold[i-1]) for i in range(2, scaffold_size-2)]
    source, rival = list(edges), list(edges)
    colors = {leaf: ZERO for leaf in range(m, scaffold_size)}
    next_vertex = 2 * scaffold_size - 2
    for crown in range(m):
        u, v, a, b, c, d = range(next_vertex, next_vertex+6)
        next_vertex += 6
        source.extend(((crown, u), (crown, v), (u, a), (u, b), (v, c), (v, d)))
        rival.extend(((crown, u), (crown, v), (u, a), (u, c), (v, b), (v, d)))
        colors.update({a: ZERO, b: ZERO, c: ONE, d: ONE})
    return adjacency(source), adjacency(rival), scaffold[0], colors


def check_multiple_gadgets():
    counts = (1, 2, 3, 6, 12, 24)
    for m in counts:
        source, rival, root, colors = gadget_pair(m)
        assert all(len(neighbors) == (1 if leaf in colors else 3)
                   for leaf, neighbors in source.items())
        assert all(len(neighbors) == (1 if leaf in colors else 3)
                   for leaf, neighbors in rival.items())
        assert min(sankoff_root(source, root, None, colors)) == m
        assert min(sankoff_root(rival, root, None, colors)) == 2*m
    return counts


if __name__ == "__main__":
    print(f"{check_single_anomalies()} one-message Fitch checks")
    histories, gaps = six_leaf_scores()
    print(f"{histories} six-taxon flip histories; exact computed gaps {gaps}")
    print("Parsimony-distance lower bounds in the gadget witness:", check_multiple_gadgets())
