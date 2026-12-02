"""Cross-check fastDNAml-model local SEM using exact hidden-state enumeration."""

import random
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import log, prod

from local_sem import (CELLS, GROUP, STATES, adjacency, certified_step, counts,
                       kernel, log_bounds, moves, pair, pattern_posteriors, terms)


PI = (Q(1, 5), Q(3, 10), Q(1, 4), Q(1, 4))
GRID = (Q(1, 4), Q(1, 2), Q(3, 4), Q(9, 10), Q(19, 20))
POWER = 2
QUARTET = {(0, 4): GRID[3], (1, 4): GRID[3], (4, 5): GRID[1],
           (2, 5): GRID[3], (3, 5): GRID[3]}
SIX = {**QUARTET, (4, 6): GRID[3], (0, 6): GRID[2], (6, 8): GRID[2],
       (5, 7): GRID[3], (2, 7): GRID[2], (7, 9): GRID[2]}
SIX.pop((0, 4))
SIX.pop((2, 5))


def brute(tree, graph, masks, rate):
    """Joint weights in the rooted representation with arbitrary internal root."""
    nodes = sorted(graph)
    masses = []
    for values in product(*(masks.get(x, STATES) for x in nodes)):
        assign = dict(zip(nodes, values))
        mass = prod(PI[assign[x]] for x in nodes)
        for (x, y), z in tree.items():
            a, b = assign[x], assign[y]
            mass *= kernel(PI, POWER, rate, z)[a][b] / PI[b]
        masses.append((assign, mass))
    normalizer = sum(mass for _, mass in masses)
    return normalizer, [(states, mass / normalizer) for states, mass in masses]


def likelihood(tree, patterns):
    graph = adjacency(tree)
    return prod(pattern_posteriors(tree, graph, masks, rate, PI, POWER)[0] ** weight
                for masks, rate, weight in patterns)


def verify():
    rng = random.Random(47202)
    tested = 0
    for tree in (QUARTET, SIX):
        graph = adjacency(tree)
        tips = [x for x in graph if len(graph[x]) == 1]
        records = tuple(moves(tree, 1, 3))
        assert records
        for _ in range(4):
            masks = {x: tuple(sorted(rng.sample(list(STATES), rng.choice((1, 1, 2)))))
                     for x in tips}
            rate = rng.randint(1, 3)
            mass, expansion = brute(tree, graph, masks, rate)
            assert mass == pattern_posteriors(tree, graph, masks, rate, PI, POWER)[0]
            totals = counts(tree, [(masks, rate, 3)], records, PI, POWER)
            for (_, (x, y)), observed in totals.items():
                expected = [sum(3 * w for states, w in expansion
                                if states[x] == a and states[y] == b)
                            for a, b in CELLS]
                assert observed == expected, (masks, rate, x, y)
                tested += 1

    source_checks = 0
    for rate, y in product((1, 2, 3), GRID):
        mat = kernel(PI, POWER, rate, y)
        for a, b in CELLS:
            assert PI[a] * mat[a][b] == PI[b] * mat[b][a]
            assert sum(mat[a]) == 1
        for _ in range(5):
            f = tuple(Q(rng.randint(0, 9), 10) for _ in STATES)
            stationary = sum(PI[b] * f[b] for b in STATES)
            for a in STATES:
                group = tuple(b for b in STATES if GROUP[b] == GROUP[a])
                conditional = sum(PI[b] * f[b] for b in group) / sum(PI[b] for b in group)
                native = y**(rate * POWER) * (f[a] - conditional)
                native += y**rate * (conditional - stationary) + stationary
                assert native == sum(mat[a][b] * f[b] for b in STATES)
                source_checks += 1

    # Alternate signals on the AC|BD quartet. All lengths start on the grid.
    patterns = [
        ({0: (0,), 1: (1,), 2: (0,), 3: (1,)}, 1, 5),
        ({0: (2,), 1: (3,), 2: (2,), 3: (3,)}, 2, 1),
        ({0: (0, 1, 2, 3), 1: (1,), 2: (0,), 3: (1,)}, 1, 1),
    ]
    records = tuple(moves(QUARTET, 1, 1))
    best, bounds = certified_step(QUARTET, patterns, PI, POWER, GRID, records)
    assert bounds[0] > 0
    assert likelihood(best, patterns) > likelihood(QUARTET, patterns)

    # With a small sweep, compare its best surrogate to direct enumeration
    # of all length tuples using exact state counts and numerical logarithms.
    objective = counts(QUARTET, patterns, records, PI, POWER)

    @lru_cache(maxsize=None)
    def score(edge, y):
        return sum(float(objective[rate, edge][index])
                   * log(float(kernel(PI, POWER, rate, y)[a][b] / PI[b]))
                   for rate in (1, 2) for index, (a, b) in enumerate(CELLS))

    def gain(move, lengths):
        removed, added = terms(move)
        return sum(score(edge, y) for edge, y in zip(added, lengths)) - sum(
            score(edge, QUARTET[edge]) for edge in removed
        )

    length_tuples = tuple(product(GRID, repeat=4))
    numeric = max(0, max(gain(move, values) for move in records for values in length_tuples))
    assert float(bounds[0]) - 1e-12 <= numeric <= float(bounds[1]) + 1e-12
    none, zero = certified_step(QUARTET, patterns, PI, POWER, GRID, ())
    assert none == QUARTET and zero == (0, 0)
    no_signal, uninformative = certified_step(
        QUARTET, [({}, 1, 1)], PI, POWER, GRID, records
    )
    assert no_signal == QUARTET and uninformative[0] == 0
    print(f"{tested} exact posterior pair tables; {source_checks} native-kernel products")
    print(f"{len(records) * len(length_tuples)} exhaustive length-and-move scores")
    print(f"Strict update, with Q gain above {float(bounds[0]):.6f} nats")


if __name__ == "__main__":
    verify()
