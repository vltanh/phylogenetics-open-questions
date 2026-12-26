#!/usr/bin/env python3
"""Independent full-projection checks for EGMA batches and persistent gains."""
from fractions import Fraction
from itertools import combinations
from random import Random

from refine import (GAP, GainCache, Move, apply, best_intervals, delta, interaction,
                    merge_patches, numerator, strict_improvement)


def subsets(n):
    for bits in range(1 << n):
        yield tuple(i for i in range(n) if (bits >> i) & 1)


def projection_score(matrix, library):
    return sum(weight * len(set(zip(matrix[i], matrix[j])) & matches)
               for (i, j), (weight, matches) in library.items())


def direct_mixed(matrix, library, p, q):
    old = projection_score(matrix, library)
    return (projection_score(apply(matrix, merge_patches([p, q])), library)
            - projection_score(apply(matrix, p), library)
            - projection_score(apply(matrix, q), library) + old)


def pair_terms(matrix, library, first, second):
    return sum(interaction(library, r, s, matrix[r][c], matrix[s][c], x, y)
               for (r, c), x in first.items() for (s, d), y in second.items() if c == d)


def check_orders(original, edit):
    assert all([x for x in a if x >= 0] == [x for x in b if x >= 0]
               for a, b in zip(original, edit))


def graph_instance(n, edges):
    row = (GAP, 0, 1, 2, 3, 4, 5)
    guard = (GAP,) * 6 + (0,)
    matrix = (row,) * n + (guard,)
    reward_cut = frozenset({(1, 0), (3, 4)})
    never = frozenset({(2, 0), (4, 2)})
    library = {(i, j): (1, reward_cut if (i, j) in edges else never)
               for i, j in combinations(range(n), 2)}
    library.update({(i, n): (1, frozenset({(0, 0)})) for i in range(n)})
    moves = [Move((v,), 0, 7, 1, True) for v in range(n)]
    return matrix, library, moves


def check_cuts():
    cases = 0
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        for chosen_edges in subsets(len(possible)):
            edges = {possible[index] for index in chosen_edges}
            matrix, library, moves = graph_instance(n, edges)
            patches = [m.patch(matrix, 6) for m in moves]
            for group in subsets(n):
                edited = apply(matrix, merge_patches(patches[i] for i in group))
                expected = sum((i in group) != (j in group) for i, j in edges)
                assert projection_score(edited, library) == expected
                check_orders(matrix, edited)
                cases += 1
    return cases


def check_regression():
    matrix, library, moves = graph_instance(2, {(0, 1)})
    matrix = matrix[:2] + (matrix[0],)
    library[0, 1] = (2, library[0, 1][1])
    for i in range(2):
        library[i, 2] = (1, frozenset({(0, 0), (3, 5)}))
    scores = []
    for group in [(), (0,), (1,), (0, 1)]:
        patches = [moves[i].patch(matrix, 6) for i in group]
        score = projection_score(apply(matrix, merge_patches(patches)), library)
        scores.append(score)
    assert scores == [2, 3, 3, 0]
    cache = GainCache(matrix, library, moves, 6)
    assert cache.value == 2 and cache.gains == {0: 1, 1: 1}
    gain, stats = cache.commit([0, 1])
    assert gain == -2 and cache.value == 0 and stats["rebuilt"] == 2


def random_case(rng):
    matrix = []
    lengths = []
    columns = 7
    for _ in range(4):
        size = rng.randint(3, 6)
        occupied = sorted(rng.sample(range(columns), size))
        row = [GAP] * columns
        for i, k in enumerate(occupied):
            row[k] = i
        matrix.append(tuple(row))
        lengths.append(size)
    library = {}
    for i, j in combinations(range(4), 2):
        count = rng.randint(1, min(lengths[i], lengths[j]))
        matches = zip(sorted(rng.sample(range(lengths[i]), count)),
                      sorted(rng.sample(range(lengths[j]), count)))
        library[i, j] = (rng.randint(1, 5), frozenset(matches))
    moves = [Move(rows, lo, hi, width, left)
             for rows in [(i,) for i in range(4)] + [(0, 2), (1, 3)]
             for lo in range(columns) for hi in range(lo + 2, columns + 1)
             for width in range(1, min(3, hi-lo)) for left in (False, True)]
    return tuple(matrix), library, moves


def test_cache():
    rng = Random(14)
    comparisons = 0
    commits = 0
    for _ in range(28):
        original, library, moves = random_case(rng)
        cache = GainCache(original, library, moves, 4)
        for _ in range(6):
            baseline = projection_score(cache.matrix, library)
            assert cache.value == baseline == numerator(cache.matrix, library)
            for idx, move in enumerate(moves):
                patch = move.patch(cache.matrix, 4)
                if patch is None:
                    assert idx not in cache.gains
                else:
                    actual = projection_score(apply(cache.matrix, patch), library) - baseline
                    assert cache.gains[idx] == actual
                    comparisons += 1
            score, chosen = cache.interval_batch()
            if score:
                gain, _ = cache.commit(chosen)
                assert gain == score > 0
            elif cache.gains:
                # Exercise cache changes even after the greedy process would stop.
                gain, _ = cache.commit([rng.choice(list(cache.gains))])
            check_orders(original, cache.matrix)
            assert cache.value == projection_score(cache.matrix, library)
            commits += 1
    return comparisons, commits


def check_quadratic():
    rng = Random(726)
    comparisons = 0
    for _ in range(30):
        matrix, library, moves = random_case(rng)
        patches = []
        for r in range(len(matrix)):
            valid = [m for m in moves if m.rows == (r,) and m.patch(matrix, 4) is not None]
            if valid:
                patches.append(rng.choice(valid).patch(matrix, 4))
        old = projection_score(matrix, library)
        one = [delta(matrix, library, patch) for patch in patches]
        two = {(i, j): pair_terms(matrix, library, x, y)
               for (i, x), (j, y) in combinations(enumerate(patches), 2)}
        for (i, j), term in two.items():
            assert term == direct_mixed(matrix, library, patches[i], patches[j])
        for group in subsets(len(patches)):
            combined = merge_patches(patches[i] for i in group)
            exact = projection_score(apply(matrix, combined), library) - old
            assert exact == sum(one[i] for i in group) + sum(two[p] for p in combinations(group, 2))
            comparisons += 1
    return comparisons


def check_intervals():
    rng = Random(19)
    for _ in range(300):
        intervals = []
        for i in range(rng.randrange(1, 9)):
            lo = rng.randrange(8)
            intervals.append((lo, rng.randrange(lo+1, 10), rng.randrange(-4, 10), i))
        expected = max(sum(intervals[i][2] for i in group) for group in subsets(len(intervals))
                       if all(intervals[i][1] <= intervals[j][0] or
                              intervals[j][1] <= intervals[i][0]
                              for i, j in combinations(group, 2)))
        actual, selected = best_intervals(intervals)
        assert expected == actual == sum(intervals[i][2] for i in selected)
    for length in range(1, 8):
        for L in range(1, 8):
            for old in range(8):
                for new in range(8):
                    assert strict_improvement(old, new-old, length, L) == (
                        Fraction(new, L) > Fraction(old, length))


def check_two_positive_windows():
    matrix = ((GAP, 0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 4, 5, GAP, 6))
    library = {(0, 1): (1, frozenset({(0, 0), (5, 6)}))}
    moves = [Move((0,), 0, 2, 1, True), Move((1,), 6, 8, 1, True),
             Move((0,), 0, 2, 1, False)]
    cache = GainCache(matrix, library, moves)
    assert cache.gains == {0: 1, 1: 1}
    gain, selected = cache.interval_batch()
    assert gain == 2 and selected == (0, 1)
    applied, _ = cache.commit(selected)
    assert applied == 2 and cache.value == 2
    assert cache.gains == {2: -1}
    assert cache.value == projection_score(cache.matrix, library)


def check_sparse():
    blocks = 150
    row = tuple(x for i in range(blocks) for x in (GAP, 2*i, 2*i+1))
    matrix = (row, row)
    library = {(0, 1): (1, frozenset((i, i) for i in range(2*blocks)))}
    moves = [Move((r,), 3*i, 3*i+2, 1, True) for r in range(2) for i in range(blocks)]
    cache = GainCache(matrix, library, moves)
    gain, stats = cache.commit([0])
    assert gain == -1
    assert stats == {"candidate_specs": 300, "formerly_active": 300,
                     "rebuilt": 1, "mixed_terms": 2}
    assert cache.gains[blocks] == 1
    assert cache.value == projection_score(cache.matrix, library)
    print("Sparse round rebuilt 1 of 300 candidate specifications and applied 2 mixed terms.")


def main():
    check_regression()
    assignments = check_cuts()
    pairs = check_quadratic()
    comparisons, commits = test_cache()
    check_intervals()
    check_sparse()
    check_two_positive_windows()
    print(f"{assignments} literal Max Cut assignments and {pairs} quadratic batch identities passed.")
    print(f"{comparisons} live cached-gain comparisons across {commits} rounds passed.")
    print("300 interval optima, 3136 ratio comparisons and the strict regression passed.")


if __name__ == "__main__":
    main()
