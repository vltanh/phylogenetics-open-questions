"""Compare exact tree and weighted-SP scores with independent finite enumerations."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from random import Random

from synthetic import quartet
from tree_capacity import (GAP, Objective, fair_proportion, incremental, left_justified,
                           make_lower, shift_pair_terms, uniform_packing, unit_cost, validate_packing)


def enumerate_paths(lengths, prefix=None):
    prefix = (0,) * len(lengths) if prefix is None else prefix
    if prefix == lengths:
        yield ()
    else:
        for subset in range(1, 1 << len(lengths)):
            emitted = tuple(i for i in range(len(lengths)) if subset & (1 << i))
            if all(prefix[i] < lengths[i] for i in emitted):
                nxt = tuple(x + (i in emitted) for i, x in enumerate(prefix))
                for suffix in enumerate_paths(lengths, nxt):
                    yield (emitted, *suffix)


def literal_scorer(data, group):
    """Find each hull edge by deletion. Enumerate all latent labels."""
    edges = data.edges
    selected = set(group)
    hull = []
    for removed, (start, _, _) in enumerate(edges):
        part = {start}
        while True:
            bigger = part | {v for k, (u, v, _) in enumerate(edges)
                             if k != removed and u in part}
            bigger |= {u for k, (u, v, _) in enumerate(edges)
                       if k != removed and v in part}
            if bigger == part:
                break
            part = bigger
        if selected & part and selected - part:
            hull.append(edges[removed])
    latent = tuple({v for first, second, _ in hull for v in (first, second)} - selected)

    @lru_cache(None)
    def column(pattern):
        known = dict(zip(group, pattern))
        pair_part = sum(matrix[known[i], known[j]] for (i, j), matrix in data.pair_terms.items()
                        if i in selected and j in selected)

        totals = []
        for labels in product(data.states, repeat=len(latent)):
            assignment = known | dict(zip(latent, labels))
            totals.append(sum(matrix[assignment[u], assignment[v]] for u, v, matrix in hull))
        return pair_part + min(totals)

    def score(path):
        used = dict.fromkeys(group, 0)
        total = 0
        for moves in path:
            pattern = tuple(data.rows[i][used[i]] if i in moves else GAP for i in group)
            total += column(pattern)
            for i in moves:
                used[i] += 1
        assert all(used[i] == len(data.rows[i]) for i in group)
        return total

    return score, column


def check_star():
    data = quartet()
    assert data.score(((0, 1, 2, 3),)) == 3
    projection_counts = []
    outputs = []
    for limit in (1, 2, 3):
        out, tables, budget = incremental(data, max_projection=limit)
        assert out.optimum == budget == 3
        projection_counts.append(len(out.forward))
        outputs.append(tables)
    assert projection_counts == [16, 10, 2]

    atlas = outputs[-1]
    state = (1, 0, 0, 0)
    triples = [table for key, table in atlas.items() if len(key) == 3]
    packet = uniform_packing(triples)
    lower = make_lower(data.leaves, [packet])
    assert lower(state) == Q(11, 3)
    # Any feasible fractional pair packing costs at most 2+1 using
    # the sum of four capacities and the capacity of the first leaf.
    for group, table in atlas.items():
        if len(group) == 2:
            expected = 2 if 0 in group else 1
            assert table.through[tuple(state[i] for i in group)] == expected
    side = atlas[(0, 1, 2)]
    bound = make_lower((0, 1, 3), [((side, Q(1)),)])
    assert bound((1, 0, 0)) == 3 and min(side.through.values()) == 2
    try:
        validate_packing(((side, Q(1)), (atlas[(0, 3)], Q(1))))
    except ValueError:
        pass
    else:
        raise AssertionError("accepted an overloaded original edge")

    # Recover a contradiction for any putative pair representation.
    matrix = unit_cost("AB")
    signs = Objective(("A", "A", "A", "A"), "AB",
                      tuple((4, i, matrix) for i in range(4)))
    star_column = signs.piece(signs.leaves).column_cost
    for i in range(4):
        assert star_column(tuple("B" if j == i else "A" for j in range(4))) == 1
    for i, j in combinations(range(4), 2):
        assert star_column(tuple("B" if k in (i, j) else "A" for k in range(4))) == 2


def check_weights():
    rooted = ((5, 4, 4), (5, 3, 6), (4, 2, 1), (4, 0, 2), (4, 1, 3))
    nodes = fair_proportion(4, 5, rooted)
    assert nodes == (Q(10, 3), Q(13, 3), Q(7, 3), Q(6))
    assert sum(nodes) == sum(w for _, _, w in rooted)
    cost = unit_cost("AB", gap=2)
    terms = {(i, j): {key: nodes[i] * nodes[j] * value for key, value in cost.items()}
             for i, j in combinations(range(4), 2)}
    data = Objective(("ABB", "BBA", "A", "BB"), "AB", pair_terms=terms)
    path = left_justified(data.rows)
    total = data.score(path)
    for rank, factor in ((2, 1), (3, 2), (4, 1)):
        projected_sum = 0
        for group in combinations(data.leaves, rank):
            literal, _ = literal_scorer(data, group)
            projected_sum += literal(tuple(moves for c in path
                                           if (moves := tuple(i for i in c if i in group))))
        assert projected_sum == factor * total


def check_shift():
    rows = ("AA", "B", "AB")
    lengths = tuple(map(len, rows))
    terms = {(i, j): {(a, b): 0 if a == b == GAP else (-4 if a == b else 2)
                     for a, b in product("AB-", repeat=2)}
             for i, j in combinations(range(len(rows)), 2)}
    shifted, offset = shift_pair_terms(terms, lengths)
    objective = Objective(rows, "AB", pair_terms=shifted)
    weights = tuple(terms.items())
    scores = []
    for path in enumerate_paths(lengths):
        cost = 0
        used = [0] * len(rows)
        for moves in path:
            pattern = tuple(row[used[i]] if i in moves else GAP for i, row in enumerate(rows))
            cost += sum(matrix[pattern[i], pattern[j]] for (i, j), matrix in weights)
            for i in moves:
                used[i] += 1
        assert objective.score(path) == cost + offset
        scores.append(cost)
    best, _, _ = incremental(objective)
    assert best.optimum - offset == min(scores)


def check_case(rng, number):
    n = 3 + number % 2
    alphabet = "AB"
    rows = tuple("".join(rng.choice(alphabet) for _ in range(rng.randrange(3)))
                 for i in range(n))
    while sum(map(len, rows)) > 6:
        rows = (*rows[:-1], rows[-1][1:])
    topology = [(n, i) for i in range(n)]
    if n == 4 and number % 4 == 1:
        topology = [(5, 4), (5, 2), (5, 3), (4, 0), (4, 1)]

    def matrix():
        return {(a, b): 0 if a == b else Q(rng.randrange(7), 2)
                for a, b in product((*alphabet, GAP), repeat=2)}

    edges = tuple((u, v, matrix()) for u, v in topology) if number % 3 != 1 else ()
    pair_terms = ({(i, j): matrix() for i, j in combinations(range(n), 2) if rng.randrange(2)}
                  if number % 3 else {})
    data = Objective(rows, alphabet, edges=edges, pair_terms=pair_terms)
    out, atlas, budget = incremental(data)
    literal, _ = literal_scorer(data, data.leaves)
    projected = {group: literal_scorer(data, group)[0] for group in atlas}
    costs, projections = [], 0
    for path in enumerate_paths(tuple(map(len, rows))):
        cost = literal(path)
        costs.append(cost)
        assert data.score(path) == cost
        if cost <= budget:
            for group, table in atlas.items():
                restricted = tuple(moves for c in path if (moves := tuple(i for i in c if i in group)))
                charged = projected[group](restricted)
                x = (0,) * len(group)
                assert table.through[x] <= charged
                for column in restricted:
                    x = tuple(j + (i in column) for i, j in zip(group, x))
                    assert table.through[x] <= charged
                    projections += 1
    assert out.optimum == min(costs) == literal(out.path)
    return len(costs), projections


def main():
    check_star()
    check_weights()
    check_shift()
    rng = Random(2980)
    counts = [check_case(rng, case) for case in range(90)]
    print(f"{sum(n for n, _ in counts)} explicit alignments over 90 fixed objectives.")
    print(f"{sum(n for _, n in counts)} budget-feasible projected prefix occurrences checked.")
    print("Strict quartet pruning, overlap conditioning and exact weighted projections verified.")


if __name__ == "__main__":
    main()
