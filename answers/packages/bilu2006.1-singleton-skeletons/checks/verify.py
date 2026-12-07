"""Independent enumeration of small alignments and vertex-cover examples."""

from collections import deque
from itertools import combinations
from random import Random

from solver import Instance, class_rows, fixed_completion, hybrid, merge, solve


def enumerate_alignments(instance):
    """Literal forward recursion, using no quotient graph or memoized DP."""
    lengths = tuple(map(len, instance.rows))

    def visit(state):
        if state == lengths:
            yield 0, []
            return
        available = [i for i, p in enumerate(state) if p < lengths[i]]
        for size in range(1, len(available) + 1):
            for chosen in combinations(available, size):
                col = frozenset((i, state[i]) for i in chosen)
                if not all(frozenset({u, v}) in instance.rewards
                           for u, v in combinations(col, 2)):
                    continue
                nxt = tuple(p + (i in chosen) for i, p in enumerate(state))
                for cost, suffix in visit(nxt):
                    yield instance.score(col) + cost, [col] + suffix

    return visit((0,) * len(lengths))


def legal(instance, solution, expected_score):
    assert sum(instance.score(c) for c in solution) == expected_score
    assert all(instance.admissible(c, frozenset()) for c in solution)
    for row in instance.rows:
        assert tuple(v for col in solution for v in col if v in row) == row


def projected_long(instance, alignment):
    return [col for col in alignment if instance.length[next(iter(col))] > 1]


def realized_pairs(alignment):
    return {frozenset({u, v}) for col in alignment for u, v in combinations(col, 2)}


def test_random():
    rng = Random(861815)
    conflict_sets = 0
    recoveries = 0
    for index in range(240):
        k = 2 + index % 3
        lengths = [tuple(rng.choice((1, 1, 2, 3)) for _ in range(rng.randrange(3)))
                   for _ in range(k)]
        if index >= 180:
            lengths[:2] = [(2, 1), (1, 2)]
        segments = [(i, j) for i, row in enumerate(lengths) for j in range(len(row))]
        rewards = {(u, v): rng.randrange(-4, 8) for u, v in combinations(segments, 2)
                   if u[0] != v[0] and lengths[u[0]][u[1]] == lengths[v[0]][v[1]]
                   and rng.randrange(4) != 0}
        if index >= 180:
            rewards.update({((0, 0), (1, 1)): 90, ((0, 1), (1, 0)): 100})
        instance = Instance(lengths, rewards)
        if index % 2:
            instance.score = lambda col: instance.pair_score(col) + (
                7 if len(col) > 2 else int(len(col) == 1)
            )
        literal = list(enumerate_alignments(instance))
        maximum = max(cost for cost, _ in literal)
        best, trace, _, conflicts = hybrid(instance)
        assert best == maximum
        legal(instance, trace, best)
        recoveries += conflicts

        _, skeleton = solve(instance, class_rows(instance, True))
        _, singletons = solve(instance, class_rows(instance, False))
        assembled, conflict = merge(instance, skeleton, singletons)
        if conflict:
            assert all(not conflict <= realized_pairs(path) for _, path in literal)
            conflict_sets += 1
        else:
            legal(instance, assembled, sum(instance.score(c) for c in skeleton + singletons))
        for ordered in (True, False):
            fixed_score, fixed_trace, _ = fixed_completion(instance, skeleton, ordered)
            legal(instance, fixed_trace, fixed_score)
            if ordered:
                qualifies = lambda path: projected_long(instance, path) == skeleton
            else:
                qualifies = lambda path: set(projected_long(instance, path)) == set(skeleton)
            assert qualifies(fixed_trace)
            assert fixed_score == max(cost for cost, path in literal if qualifies(path))
    assert conflict_sets >= 60 and recoveries >= 60
    print("Global and fixed-skeleton optima and cycle witnesses agree with literal alignment enumeration.")


def test_gap():
    for m in range(3, 24):
        sizes = [[2] + [1] * m, [1] * m + [2]]
        weights = {((0, 0), (1, m)): 2}
        weights.update({((0, j + 1), (1, j)): 1 for j in range(m)})
        instance = Instance(sizes, weights, lambda col: sizes[min(col)[0]][min(col)[1]]
                            * (len(col) - 1))
        _, skeleton = solve(instance, class_rows(instance, True))
        score, alignment, _ = fixed_completion(instance, skeleton)
        assert score == 2
        legal(instance, alignment, score)
        best, merged, _, conflicts = hybrid(instance)
        assert best == m and conflicts > 0
        legal(instance, merged, best)
    print("The two-row family has skeleton ratio 2/m, and the exact search recovers the global optimum.")


def test_localization():
    # Partial anchors on overlapping row pairs, with one aligned pair of singleton rows.
    groups = [frozenset({(0, 0), (1, 0)}), frozenset({(1, 1), (2, 1)})]
    instance = Instance([[2, 1], [2, 2], [1, 2]],
                        {((0, 0), (1, 0)): 4, ((1, 1), (2, 1)): 4,
                         ((0, 1), (2, 0)): 3})
    answer, path, parts = fixed_completion(instance, groups)
    assert answer == 11 and parts == [2, 2, 2]
    legal(instance, path, answer)

    # Fixed order can matter even when two anchors can be freely permuted.
    groups = [frozenset({(0, 1)}), frozenset({(1, 0)})]
    instance = Instance([[1, 2], [2, 1]], {((0, 0), (1, 1)): 5})
    assert fixed_completion(instance, groups, ordered=False)[0] == 5
    assert fixed_completion(instance, list(reversed(groups)), ordered=True)[0] == 5
    assert fixed_completion(instance, groups, ordered=True)[0] == 0
    print("Partial-width anchor factorization and fixed-order effect checked")


def test_three_row_cycle():
    sizes = [[2, 2], [2, 1], [1, 2]]
    rewards = {((0, 1), (1, 0)): 4, ((1, 1), (2, 0)): 8, ((0, 0), (2, 1)): 6}
    instance = Instance(sizes, rewards)
    _, longer = solve(instance, class_rows(instance, True))
    _, shorter = solve(instance, class_rows(instance, False))
    merged, conflict = merge(instance, longer, shorter)
    assert merged is None and len(conflict) == 3
    literal = list(enumerate_alignments(instance))
    assert all(not conflict <= realized_pairs(path) for _, path in literal)
    assert hybrid(instance)[0] == max(cost for cost, _ in literal) == 14
    print("Three-row mixed cycle checked with three necessary match witnesses")


def word_length(words, alphabet):
    """Independent shortest-supersequence oracle by BFS on word prefixes."""
    start = (0,) * len(words)
    end = tuple(map(len, words))
    pending = deque([(start, 0)])
    seen = {start}
    while pending:
        x, d = pending.popleft()
        if x == end:
            return d
        for letter in alphabet:
            y = tuple(j + (j < len(word) and word[j] == letter) for word, j in zip(words, x))
            if y not in seen:
                seen.add(y)
                pending.append((y, d + 1))
    raise AssertionError("Unreachable target")


def test_cover():
    for n in range(1, 5):
        graph_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(graph_edges)):
            edges = [edge for j, edge in enumerate(graph_edges) if mask & (1 << j)]
            touched = {v for edge in edges for v in edge}
            rows = [word for u, v in edges for word in ((u, v), (v, u))]
            rows.extend((v,) for v in range(n) if v not in touched)
            minimum_cover = min(k for k in range(n + 1)
                                if any(all(u in cover or v in cover for u, v in edges)
                                       for cover in combinations(range(n), k)))
            optimum_len = word_length(rows, range(n))
            assert optimum_len == n + minimum_cover
    print("The vertex-cover formula matches the independent supersequence oracle.")


def test_all_skeletons():
    instance = Instance(
        [[2, 1, 2], [1, 2], [2, 1]],
        {((0, 0), (1, 1)): -2, ((0, 0), (2, 0)): 3, ((0, 2), (1, 1)): 7,
         ((0, 2), (2, 0)): -4, ((1, 1), (2, 0)): 5,
         ((0, 1), (1, 0)): 6, ((0, 1), (2, 1)): -3, ((1, 0), (2, 1)): 4},
    )
    literal = list(enumerate_alignments(instance))
    ordered_values = {}
    unordered_values = {}
    for value, trace in literal:
        order = tuple(projected_long(instance, trace))
        partition = frozenset(order)
        ordered_values[order] = max(value, ordered_values.get(order, value))
        unordered_values[partition] = max(value, unordered_values.get(partition, value))
    for order, expected in ordered_values.items():
        value, trace, _ = fixed_completion(instance, order, ordered=True)
        legal(instance, trace, value)
        assert value == expected and tuple(projected_long(instance, trace)) == order
    for partition, expected in unordered_values.items():
        value, trace, _ = fixed_completion(instance, partition, ordered=False)
        legal(instance, trace, value)
        assert value == expected and frozenset(projected_long(instance, trace)) == partition
    print("Every feasible skeleton on the synthetic instance matches its literal optimum.")


def test_input_boundaries():
    instance = Instance((iter(row) for row in [[2, 1], [1, 2]]),
                        {((0, 0), (1, 1)): 2, ((0, 1), (1, 0)): 3})
    assert hybrid(instance)[0] == 3
    assert not instance.admissible(frozenset(), frozenset())
    assert not instance.admissible(frozenset({(2, 0)}), frozenset())
    for rows, edges in [
        ([[0]], {}),
        ([[1.5]], {}),
        ([[1]], {((0, 0), (0, 0)): 1}),
        ([[1]], {((0, 0), (1, 0)): 1}),
    ]:
        try:
            Instance(rows, edges)
        except ValueError:
            continue
        raise AssertionError("An invalid instance was accepted")
    print("Generator rows, nonempty columns and segment input validation checked.")


if __name__ == "__main__":
    test_random()
    test_localization()
    test_gap()
    test_three_row_cycle()
    test_cover()
    test_all_skeletons()
    test_input_boundaries()
