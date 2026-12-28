"""Exact multi-kernel and nonuniform spectral checks on abstract states."""

import json
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random

from blocks import maximal
from pairwise import pair_intervals
from snap_search import completions, geometry


STATES = range(3)
ROOT = (F(1, 3),) * 3
PENDANT = (1, 2, 1, 1, 2)
MENU = (1, 3)
MODES = ((1, -1, 0), (1, 1, -2))
FIDELITIES = (F(3, 4), F(1, 2))
NORMS = (2, 6)


@cache
def kernel(length):
    return tuple(tuple(
        F(1, 3) + sum(phi ** length * mode[x] * mode[y] / norm
                      for mode, phi, norm in zip(MODES, FIDELITIES, NORMS))
        for y in STATES
    ) for x in STATES)


@cache
def direction(tree):
    """Assign internal vertex indices without using any split representation."""
    interior_edges = []
    leaf_edges = [(0, 0)]
    count = 1

    def visit(node, parent):
        nonlocal count
        if isinstance(node, int):
            leaf_edges.append((parent, node))
            return
        vertex = count
        count += 1
        interior_edges.append((parent, vertex))
        for branch in node:
            visit(branch, vertex)

    for branch in tree:
        visit(branch, 0)
    return count, tuple(interior_edges), tuple(leaf_edges)


def joint_site_scores(tree, lengths, sites):
    """Enumerate internal-state assignments and sum out pendant states."""
    count, branches, leaves = direction(tree)
    incoming = [
        tuple(tuple(sum(kernel(PENDANT[i])[s][x] * row[i][x] for x in STATES)
                    for s in STATES) for i in range(len(PENDANT)))
        for row in sites
    ]
    totals = [F(0)] * len(sites)
    for assignment in product(STATES, repeat=count):
        mass = ROOT[assignment[0]] * prod(
            kernel(length)[assignment[a]][assignment[b]]
            for (a, b), length in zip(branches, lengths, strict=True)
        )
        for s, row in enumerate(incoming):
            totals[s] += mass * prod(row[leaf][assignment[parent]] for parent, leaf in leaves)
    return tuple(totals)


def profile_value(tree, sites, multiplicities):
    """Score by a subset recurrence with the same kernel used in every site."""
    def extend(row, length):
        return tuple(sum(kernel(length)[x][y] * row[s * 3 + y] for y in STATES)
                     for s in range(len(sites)) for x in STATES)

    @cache
    def incoming(node):
        if isinstance(node, int):
            row = tuple(f for site in sites for f in site[node])
            return (extend(row, PENDANT[node]),)
        return maximal(extend(row, length) for row in join(node) for length in MENU)

    @cache
    def subset(arms):
        if len(arms) == 1:
            return incoming(arms[0])
        return maximal(extend(row, length) for row in join(arms) for length in MENU)

    @cache
    def join(arms):
        def candidates():
            for size in range(len(arms) - 1):
                for selected in combinations(range(1, len(arms)), size):
                    left = (arms[0],) + tuple(arms[i] for i in selected)
                    right = tuple(arms[i] for i in range(1, len(arms)) if i not in selected)
                    for v, w in product(subset(left), subset(right)):
                        yield tuple(x * y for x, y in zip(v, w, strict=True))
        return maximal(candidates())

    outside, = incoming(0)
    return max(prod(
        sum(ROOT[x] * row[s * 3 + x] * outside[s * 3 + x] for x in STATES) ** count
        for s, count in enumerate(multiplicities)
    ) for row in join(tree))


def path_lengths(tree, lengths):
    _, branches, leaves = direction(tree)
    adjacency = {}

    def edge(a, b, length):
        adjacency.setdefault(a, {})[b] = length
        adjacency.setdefault(b, {})[a] = length

    for (a, b), length in zip(branches, lengths, strict=True):
        edge(a, b, length)
    for a, leaf in leaves:
        edge(a, -1 - leaf, PENDANT[leaf])

    def from_port(node, target, parent):
        if node == target:
            return 0
        for child, length in adjacency[node].items():
            if child != parent:
                rest = from_port(child, target, node)
                if rest is not None:
                    return length + rest
        return None

    return {pair: from_port(-1 - pair[0], -1 - pair[1], None)
            for pair in combinations(range(len(PENDANT)), 2)}


def spectral_cap(intervals, messages):
    failures = tuple(tuple(1 - x for x in msg) for msg in messages)
    means = tuple(sum(row) / 3 for row in failures)
    upper = {}
    for (i, j), (lo, hi) in intervals.items():
        bound = means[i] * means[j]
        for mode, phi, norm in zip(MODES, FIDELITIES, NORMS):
            coefficient = (
                sum(x * v for x, v in zip(mode, failures[i]))
                * sum(x * v for x, v in zip(mode, failures[j])) / (3 * norm)
            )
            bound += max(coefficient * phi ** lo, coefficient * phi ** hi)
        upper[i, j] = bound
    weights = (1, 2, 0, 1, 3)
    first = sum(w * p for w, p in zip(weights, means))
    second = sum(w * w * p for w, p in zip(weights, means))
    second += 2 * sum(weights[i] * weights[j] * value for (i, j), value in upper.items())
    return 1 - first ** 2 / second if second > 0 else F(1)


def check():
    rng = Random(1623)
    sites = tuple(tuple(tuple(F(rng.randint(0, 12), 12) for _ in STATES)
                        for _ in PENDANT) for _ in range(3))
    powers = (1, 2, 1)
    explored = 0
    strict = False
    assert all(sum(row) == 1 and all(p >= 0 for p in row)
               for t in range(1, 10) for row in kernel(t))
    for partial in ((1, 2, 3, 4), ((1, 2), 3, 4)):
        scores = []
        distances = []
        for tree in completions(partial):
            cuts, unresolved = geometry(tree)
            assert not unresolved
            for lengths in product(MENU, repeat=len(cuts)):
                scores.append(joint_site_scores(tree, lengths, sites))
                distances.append(path_lengths(tree, lengths))
                explored += 1
        intervals = {pair: (min(table[pair] for table in distances),
                            max(table[pair] for table in distances)) for pair in distances[0]}
        expected = {pair: (F(1, 2) ** high, F(1, 2) ** low)
                    for pair, (low, high) in intervals.items()}
        assert pair_intervals(
            partial, len(PENDANT), tuple(F(1, 2) ** i for i in PENDANT),
            (F(1, 2) ** max(MENU), F(1, 2) ** min(MENU)),
        ) == expected
        for site, row in enumerate(sites):
            assert max(score[site] for score in scores) <= spectral_cap(intervals, row) <= 1
        exact = max(prod(val ** count for val, count in zip(score, powers)) for score in scores)
        one_block = profile_value(partial, sites, powers)
        two_blocks = profile_value(partial, sites[:2], powers[:2]) * profile_value(
            partial, sites[2:], powers[2:],
        )
        singletons = prod(profile_value(partial, (row,), (count,))
                          for row, count in zip(sites, powers))
        assert exact == one_block <= two_blocks <= singletons
        strict |= exact < singletons
    assert strict
    return {
        "reconnection_and_kernel_assignments": explored,
        "strict_tightening_with_site_blocks": strict,
        "path_endpoints_and_two_spectral_modes": True,
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
