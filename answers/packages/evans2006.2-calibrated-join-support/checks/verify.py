"""Exhaustive finite checks for calibrated neighbor-joining histories."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random

from support import DistanceState, Tree, constrained_sampler, history_counts, panel_step, sample_panel


def inject(tree, taxon, left, right):
    edges = {v: set(neighbors) for v, neighbors in tree.edges.items()}
    center = max(edges) + 1
    leaf = center + 1
    edges[left].remove(right)
    edges[left].add(center)
    edges[right].remove(left)
    edges[right].add(center)
    edges[center] = {left, right, leaf}
    edges[leaf] = {center}
    return Tree(edges, {**tree.leaves, leaf: 1 << taxon})


def all_trees(maximum):
    trees = [Tree({0: {3}, 1: {3}, 2: {3}, 3: {0, 1, 2}}, {0: 1, 1: 2, 2: 4})]
    yield 3, trees
    for n in range(4, maximum + 1):
        trees = [inject(tree, n - 1, left, right) for tree in trees
                 for left, adj in tree.edges.items() for right in adj if left < right]
        yield n, trees


def histories(tree):
    """Literal full histories using repeated recomputation of terminal pairs."""
    if len(tree.leaves) == 3:
        yield ()
    else:
        for (left, a), (right, b) in combinations(tree.leaves.items(), 2):
            if tree.edges[left] != tree.edges[right]:
                continue
            pair = tuple(sorted((a, b)))
            center = next(iter(tree.edges[left]))
            for suffix in histories(tree.contract(center, pair)):
                yield (pair,) + suffix


def propagated_mass(panel, probability=Fraction(1)):
    if len(panel[0][1].leaves) == 3:
        normalizer = sum(rate for _, _, rate in panel)
        for i, _, rate in panel:
            yield i, probability * rate / normalizer
        return
    options = panel_step(panel)
    mass = {pair: sum(item[0] for item in entries) for pair, entries in options.items()}
    normalizer = sum(mass.values())
    for pair, entries in options.items():
        new_panel = [(i, tree.contract(vertex, pair), rate)
                     for _, i, tree, vertex, rate in entries]
        yield from propagated_mass(new_panel, probability * mass[pair] / normalizer)


def verify():
    checks = Counter()
    rng = Random(8293)
    for n, trees in all_trees(8):
        total_unrestricted = 0
        multiplicities = Counter()
        unrestricted_panel = []
        for i, tree in enumerate(trees):
            literal = list(histories(tree))
            first = Counter(h[0] for h in literal if h)
            count, faster_first = history_counts(tree)
            assert count == len(literal) and faster_first == first
            assert sum(faster_first.values()) == (count if n > 3 else 0)
            checks["tree history totals"] += 1
            checks["first-join counts"] += len(first)
            multiplicities[count] += 1
            total_unrestricted += count
            unrestricted_panel.append((i, tree, Fraction(1, count)))
        expected = 1
        for m in range(4, n + 1):
            expected *= m * (m - 1) // 2
        assert total_unrestricted == expected
        if n == 6:
            assert multiplicities == {8: 90, 12: 15}
        if 4 <= n <= 7:
            for members in (unrestricted_panel, rng.sample(unrestricted_panel, min(7, len(trees)))):
                weights = {i: (i * 11 + 1) % 13 + 1 for i, _, _ in members}
                weighted = [(i, t, rate * weights[i]) for i, t, rate in members]
                actual = defaultdict(Fraction)
                for i, probability in propagated_mass(weighted):
                    actual[i] += probability
                    checks["propagated history masses"] += 1
                assert actual == {i: Fraction(w, sum(weights.values())) for i, w in weights.items()}
            for _ in range(20):
                i, history = sample_panel(trees, [i % 7 for i in range(len(trees))], rng)
                assert i % 7 and history in set(histories(trees[i]))
                checks["sampled histories"] += 1
    for n in (17, 61, 121):
        tree = Tree({0: {3}, 1: {3}, 2: {3}, 3: {0, 1, 2}}, {0: 1, 1: 2, 2: 4})
        for taxon in range(3, n):
            edges = [(a, b) for a, adj in tree.edges.items() for b in adj if a < b]
            tree = inject(tree, taxon, *rng.choice(edges))
        count, first = history_counts(tree)
        assert sum(first.values()) == count
        for pair, center in tree.cherries():
            assert first[pair] == history_counts(tree.contract(center, pair))[0]
            checks["large tree first-join counts"] += 1

    # Diamond with parallel edges, unequal topology multiplicities, and a dead end.
    edges = {0: [("a", 1), ("b", 1), ("c", 2), ("dead", 3)],
             1: [("x", 4), ("y", 5)], 2: [("x", 4)]}
    terminal = {4: "T", 5: "U"}
    choices, absent = constrained_sampler(0, lambda s: edges.get(s, ()), terminal.get,
                                          {"T": 8, "U": 2, "V": 1})
    assert absent == {"V"}
    actual = defaultdict(Fraction)
    for _, child, prefix in choices(0):
        for _, next_state, conditional in choices(child):
            actual[terminal[next_state]] += prefix * conditional
    assert actual == {"T": Fraction(4, 5), "U": Fraction(1, 5)}
    assert choices(0) == [("a", 1, Fraction(11, 30)), ("b", 1, Fraction(11, 30)),
                          ("c", 2, Fraction(4, 15))]
    checks["parallel-edge restricted conditional masses"] += 3

    for _ in range(30):
        matrix = [[0] * 6 for _ in range(6)]
        for i, j in combinations(range(6), 2):
            matrix[i][j] = matrix[j][i] = rng.randrange(1, 9)
        root = DistanceState.from_matrix(matrix)

        def literal(state):
            if state.terminal() is not None:
                yield state.terminal()
            else:
                for _, child in state.children():
                    yield from literal(child)

        labels = Counter(literal(root))
        weights = {label: (i + 1) ** 2 for i, label in enumerate(sorted(labels, key=sorted))}
        next_moves, absent = constrained_sampler(root, DistanceState.children,
                                                 DistanceState.terminal, weights)
        assert not absent
        checks["distance matrices with multiple reachable trees"] += len(labels) > 1

        def propagate(state, probability):
            if state.terminal() is not None:
                yield state.terminal(), probability
            else:
                for _, child, conditional in next_moves(state):
                    yield from propagate(child, probability * conditional)

        actual = defaultdict(Fraction)
        for label, probability in propagate(root, Fraction(1)):
            actual[label] += probability
            assert probability == Fraction(weights[label], sum(weights.values()) * labels[label])
            checks["distance-restricted history masses"] += 1
        assert actual == {label: Fraction(weight, sum(weights.values()))
                          for label, weight in weights.items()}
    print(dict(checks))


if __name__ == "__main__":
    verify()
