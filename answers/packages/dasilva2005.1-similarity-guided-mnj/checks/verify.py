"""Independent schedule search and graph-based BME checks for small inputs."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from random import Random

from mnj import enumerate_mnj, farthest_first, initial, reference_lower_bound


def graph_bme(active, graph, matrix):
    center = max(graph, default=len(matrix) - 1) + 1
    tree = {node: neighbors.copy() for node, neighbors in graph.items()}
    tree[center] = list(active)
    for node in active:
        tree.setdefault(node, []).append(center)
    counts = {}
    for start in range(len(matrix)):
        queue = [(start, -1, 0)]
        while queue:
            node, parent, depth = queue.pop()
            if node > start and node < len(matrix):
                counts[start, node] = depth - 1
            queue.extend((v, node, depth + 1) for v in tree[node] if v != parent)
    return sum(matrix[i][j] / (1 << length) for (i, j), length in counts.items())


def histories(matrix, absolute, relative):
    n = len(matrix)
    diagonals = tuple(tuple(F(v) for v in row) for row in matrix)
    d0 = {(i, j): diagonals[i][j] for i in range(n) for j in range(n)}
    counts = defaultdict(int)
    answers = {}

    def search(d, active, groups, splits, graph, settled):
        m = len(active)
        counts[n - m] += 1
        if m == 3:
            score = settled + sum(d[a, b] for a, b in combinations(active, 2)) / 2
            assert score == graph_bme(active, graph, diagonals)
            assert answers.setdefault(splits, score) == score
            return
        next_id = n + (n - m)
        proposals = []
        for a, b in combinations(active, 2):
            keep = [c for c in active if c not in (a, b)]
            child = {(c, e): d[c, e] for c in keep for e in keep}
            for c in keep:
                child[next_id, c] = child[c, next_id] = (d[a, c] + d[b, c] - d[a, b]) / 2
            child[next_id, next_id] = F(0)
            new_active = keep + [next_id]
            next_settled = settled + d[a, b]
            length = next_settled + sum(child[c, e] for c, e in
                                        combinations(new_active, 2)) / (m - 2)
            proposals.append((length, a, b, child, new_active, next_settled))
        best = min(candidate[0] for candidate in proposals)
        for length, a, b, child, new_active, next_settled in proposals:
            if length > best + absolute + relative * abs(best):
                continue
            new_group = groups[a] | groups[b]
            side, other = sum(1 << x for x in new_group), sum(
                1 << x for x in range(n) if x not in new_group
            )
            g = {v: ns.copy() for v, ns in graph.items()}
            g[next_id] = [a, b]
            g.setdefault(a, []).append(next_id)
            g.setdefault(b, []).append(next_id)
            search(child, new_active, groups | {next_id: new_group},
                   splits | {min(side, other)}, g, next_settled)

    search(d0, list(range(n)), {a: {a} for a in range(n)},
           frozenset(), {}, F(0))
    return answers, counts


def check():
    generator = Random(7312)
    matrices = 0
    trees = 0
    schedules = 0
    corridors = 0
    dispersion = 0
    for n in range(3, 8):
        for replicate in range(9):
            matrix = [[0] * n for _ in range(n)]
            for a, b in combinations(range(n), 2):
                matrix[a][b] = matrix[b][a] = F(generator.randrange(-3, 16), 5)
            for absolute, relative in [(0, 0), (F(1, 3), F(1, 5)), (1, 0)]:
                simple, counts = histories(matrix, absolute, relative)
                output, _ = enumerate_mnj(matrix, absolute=absolute, relative=relative)
                assert simple == {s: l for s, (l, _) in output.items()}
                matrices += 1
                trees += len(output)
                schedules += counts[n - 3]
                full = (1 << n) - 1
                reference = next(iter(simple))
                cap = simple[reference] + F(1, 5)
                for radius in range(0, 2 * n - 5, 2):
                    restricted, _ = enumerate_mnj(
                        matrix, absolute=absolute, relative=relative,
                        max_length=cap, reference=reference, radius=radius,
                    )
                    assert set(restricted) == {
                        s for s, length in simple.items()
                        if len(s ^ reference) <= radius and length <= cap
                    }
                    corridors += 1

    n = 6
    star = [[int(a != b) for b in range(n)] for a in range(n)]
    completions, _ = enumerate_mnj(star)
    assert len(completions) == 105
    full = (1 << n) - 1
    bound_checks = 0
    for tree in completions:
        for size in range(len(tree) + 1):
            for subset in combinations(tree, size):
                subset = frozenset(subset)
                for other in completions:
                    best = min(len(other ^ extension) for extension in completions
                               if subset <= extension)
                    assert reference_lower_bound(subset, other, full) == best
                    bound_checks += 1

    from types import SimpleNamespace

    keys = sorted(completions, key=lambda x: sorted(x))
    for _ in range(90):
        picked = generator.sample(keys, generator.randrange(4, 10))
        limit = generator.randint(2, 4)
        ranked = [(n, SimpleNamespace(splits=s)) for n, s in enumerate(picked)]
        chosen = farthest_first(ranked, limit)
        def separation(selection):
            return min(len(a ^ b) for a, b in combinations(selection, 2))
        attained = separation([record.splits for _, record in chosen])
        optimum = max(separation(subset) for subset in combinations(picked, limit))
        assert chosen[0] == ranked[0] and 2 * attained >= optimum
        dispersion += 1

    h = 8
    cherries = [[0 if a == b else 2 if a // 2 == b // 2 else 4
                 for b in range(2 * h)] for a in range(2 * h)]
    output, widths = enumerate_mnj(cherries)
    assert widths[:h + 1] == [comb(h, k) for k in range(h + 1)]
    assert len(output) == 10395
    print(f"{matrices} exact searches, {trees} final topologies counted per search, "
          f"{schedules} graph-based terminal schedule checks")
    print(f"{corridors} verified reference/length corridors, {bound_checks} sharp "
          f"completion bounds, {dispersion} dispersion checks")
    print(f"Eight cherries: {factorial(h)} histories through the first eight merges, "
          f"one canonical state at that depth, {len(output)} final binary refinements")
    assert len(initial(star).roots) == 6


if __name__ == "__main__":
    check()
