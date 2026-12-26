"""Independent small-instance checks for the island and profile certificates."""
from fractions import Fraction as F
from itertools import product
from math import prod

from f81 import Model, Tree, edge, profile_interval, spr_neighbors
from islands import audit_island


def all_trees(n):
    trees = [Tree(((-1, 0), (-1, 1), (-1, 2)), 3)]
    for leaf in range(3, n):
        fresh = 1 - leaf
        children = []
        for tree in trees:
            for branch in tree.edges:
                edges = set(tree.edges) - {branch}
                edges.update(edge(fresh, node) for node in (*branch, leaf))
                children.append(Tree(tuple(sorted(edges)), tree.n + 1))
        trees = children
    return trees


def verify_neighborhood():
    for n, count in ((4, 3), (5, 15), (6, 105)):
        trees = all_trees(n)
        assert len(set(trees)) == count
        all_neighbors = {t: set(spr_neighbors(t)) for t in trees}
        assert all(len(v) == 2 * (n - 3) * (2 * n - 7) for v in all_neighbors.values())
        assert all(t in all_neighbors[u] for t, adjacent in all_neighbors.items() for u in adjacent)


def verify_profile_boxes():
    test = 0
    for tree in all_trees(4):
        pi = (F(1, 2), F(1, 3), F(1, 6))
        for pattern in ((0, 0, 1, 1), (2, 1, 0, 2), (1, None, 0, 1), (None,) * 4):
            model = Model(tree, pi, [(pattern, 1)])
            corners = (model.likelihood([model.transition(x) for x in lengths])
                       for lengths in product((F(0), F(1)), repeat=len(tree.edges)))
            assert max(corners) == model.one_pattern_cap(pattern)
            test += 1
        model = Model(tree, pi, [((0, 0, 1, 1), 1), ((2, 1, 0, 2), 2)])
        box = tuple((F(i, 7), F(i + 2, 7)) for i in range(len(tree.edges)))
        lower, upper = model.box_bounds(box)
        factor = prod(model.pilot(a, b)[1] for a, b in box) ** 3
        assert lower <= upper <= factor * lower
        for a, b in box:
            x, rho = model.pilot(a, b)
            matrix, majorant = model.transition(x), model.envelope(a, b)
            assert all(majorant[i][j] <= rho * matrix[i][j] for i in model.states for j in model.states)
            assert majorant[2][2] == rho * matrix[2][2]
            assert majorant[2][0] == rho * matrix[2][0]
        grid = (model.likelihood([model.transition(x) for x in lengths])
                for lengths in product(*(tuple({a, (a + b) / 2, b}) for a, b in box)))
        assert max(grid) <= upper
        first = profile_interval(model, F(0), 0)
        later = profile_interval(model, F(0), 12)
        assert first[0] <= later[0] <= later[1] <= first[1]
    return test


def verify_interval_sharpness():
    graph = {0: (1, 2), 1: (0, 3), 2: (0, 4), 3: (1, 4), 4: (2, 3, 5), 5: (4,)}
    bounds = {0: (8, 9), 1: (5, 7), 2: (2, 3), 3: (3, 8), 4: (10, 12), 5: (1, 4)}
    water = 5
    result = audit_island(0, graph.__getitem__, bounds.__getitem__, water)

    def true_island(weights):
        pending, seen = [0], {0}
        while pending:
            for node in graph[pending.pop()]:
                if node not in seen and weights[node] >= water:
                    seen.add(node)
                    pending.append(node)
        return seen

    assignments = [dict(enumerate(values)) for values in product(*bounds.values())]
    components = [true_island(score) for score in assignments]
    assert set.intersection(*components) == result.certain
    assert set.union(*components) == result.possible
    peaks = [max(score[node] for node in component) for score, component in zip(assignments, components)]
    assert (min(peaks), max(peaks)) == result.peak_interval
    regret = {p: max(F(value, score[p]) for value, score in zip(peaks, assignments)) for p in result.certain}
    assert regret[result.candidate] == min(regret.values()) == result.worst_ratio
    assert result.dry_boundary == {2, 5}
    # A one-step ascent at the seed stops, but the exact island has a higher endpoint.
    true = {0: 8, 1: 5, 2: 3, 3: 6, 4: 11, 5: 4}
    assert max(true[u] for u in graph[0]) < true[0]
    exact = audit_island(0, graph.__getitem__, lambda u: (true[u], true[u]), water)
    assert exact.candidate == 4 and exact.worst_ratio == 1


def verify_ratchet_polish(state_count):
    trees = all_trees(4)
    # Two copies of a split character and one constant character.
    pattern = (0, 0, 1, 1)
    weights = ((pattern, 2), ((0, 0, 0, 0), 1))
    frequencies = (F(1, state_count),) * state_count
    by_tree = {}
    for tree in trees:
        model = Model(tree, frequencies, weights)
        endpoints = ([F(0)] * len(tree.edges),
                     [F(0) if max(e) < 0 else F(1) for e in tree.edges])
        lo, hi, _ = profile_interval(model, F(1, 10), 12, witnesses=endpoints)
        by_tree[tree] = lo, hi
    guess = next(tree for tree in trees if tree.splits != {12})
    water = F(1, state_count**12)
    good_witness = F(1, state_count**6)
    alternative_cap = F(1, state_count**7)
    result = audit_island(guess, spr_neighbors, by_tree.__getitem__, water)
    assert result.certain == result.possible == set(trees)
    assert result.candidate.splits == {12}
    assert by_tree[guess][1] <= alternative_cap < good_witness <= by_tree[result.candidate][0]
    assert result.worst_ratio == 1
    ranked_island = audit_island(result.candidate, spr_neighbors, by_tree.__getitem__,
                                 (alternative_cap + good_witness) / 2)
    assert len(ranked_island.certain) == len(ranked_island.possible) == 1
    return result.peak_interval


if __name__ == "__main__":
    verify_neighborhood()
    print("Verified all SPR neighbor counts and reversals through six taxa")
    print(f"Matched {verify_profile_boxes()} exact single-pattern maxima by exhaustive corner search")
    verify_interval_sharpness()
    print("Matched sharp component, peak and minimax regret bounds over 64 endpoint assignments")
    for q in (2, 4):
        print(f"Certified the exact maximizing quartet in the {q}-state weighted example: {verify_ratchet_polish(q)}")
