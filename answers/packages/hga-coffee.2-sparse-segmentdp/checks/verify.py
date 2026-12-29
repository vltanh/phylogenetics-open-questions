"""Exhaustive DP and independent COFFEE and HGA replay checks."""

from fractions import Fraction
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from hga import Individual, Settings, Trial, next_generation, synthetic
from scoring import Library, columns, dense_pairs, segment_dp, sparse_pairs, validate


def check_grids():
    def compare(m, n, flat):
        left, right = range(m), range(n)
        weights = {(i, j): flat[i * n + j] for i in left for j in right if flat[i * n + j]}
        assert dense_pairs(left, right, lambda i, j: weights.get((i, j), 0)) == sparse_pairs(n, weights)

    for flat in product(range(2), repeat=9):
        compare(3, 3, flat)
    for flat in product(range(3), repeat=6):
        compare(2, 3, flat)
    rng = Random(4005)
    for _ in range(450):
        m, n = rng.randrange(9), rng.randrange(9)
        compare(m, n, [rng.randrange(8) for _ in range(m * n)])
    return 512 + 729 + 450


def pair_score(alignment, library):
    supported = total = 0
    for i, j in combinations(range(len(library.lengths)), 2):
        matches = {(p, q) for (row, p), contacts in library.links.items()
                   if row == i and (q := contacts.get(j)) is not None}
        projected = [(c[i], c[j]) for c in alignment if c[i] or c[j]]
        total += library.weight[i][j] * len(projected)
        supported += library.weight[i][j] * sum(pair in matches for pair in projected)
    return supported, total


def direct_segment(segment, group, library):
    n = len(library.lengths)
    other = set(range(n)) - group
    first = [tuple(r if i in group else 0 for i, r in enumerate(c))
             for c in segment if any(c[i] for i in group)]
    second = [tuple(r if i in other else 0 for i, r in enumerate(c))
              for c in segment if any(c[i] for i in other)]
    def hit(a, b):
        return sum(bool(a[i] and b[j] and library.links.get((i, a[i]), {}).get(j) == b[j])
                   for i in group for j in other)
    table = [[0] * (len(second) + 1) for _ in range(len(first) + 1)]
    for i, a in enumerate(first, 1):
        for j, b in enumerate(second, 1):
            table[i][j] = max(table[i - 1][j], table[i][j - 1], table[i - 1][j - 1] + hit(a, b))
    i, j = len(first), len(second)
    trace = []
    while i or j:
        if i and table[i][j] == table[i - 1][j]:
            trace.append(first[i - 1])
            i -= 1
        elif j and table[i][j] == table[i][j - 1]:
            trace.append(second[j - 1])
            j -= 1
        else:
            trace.append(tuple(a + b for a, b in zip(first[i - 1], second[j - 1])))
            i, j = i - 1, j - 1
    return table[-1][-1], tuple(reversed(trace))


def check_segments():
    rng = Random(7)
    for _ in range(420):
        n = rng.randint(2, 8)
        lengths = tuple(rng.randint(1, 14) for _ in range(n))
        matches = []
        for i, j in combinations(range(n), 2):
            count = rng.randrange(min(lengths[i], lengths[j]) + 1)
            xs = sorted(rng.sample(range(1, lengths[i] + 1), count))
            ys = sorted(rng.sample(range(1, lengths[j] + 1), count))
            matches.append((i, j, Fraction(rng.randrange(9), rng.randrange(1, 10)), list(zip(xs, ys))))
        library = Library.build(lengths, matches)
        width = max(lengths) + 4
        gapped = []
        for size in lengths:
            occupied = set(rng.sample(range(width), size))
            tokens = iter(range(1, size + 1))
            gapped.append(tuple(next(tokens) if i in occupied else 0 for i in range(width)))
        alignment = columns(gapped)
        global_score = pair_score(alignment, library)
        assert library.score(alignment) == global_score
        start, end = sorted(rng.sample(range(len(alignment) + 1), 2))
        segment = alignment[start:end]
        group = set(rng.sample(range(n), rng.randint(1, min(2, n - 1))))
        result = segment_dp(segment, group, library, True)
        assert result == segment_dp(segment, group, library, False)
        assert result == direct_segment(segment, group, library)
        child = alignment[:start] + result[1] + alignment[end:]
        assert library.splice_score(global_score, segment, result[1]) == pair_score(child, library)
        validate(child, library)
    return 420


def check_order():
    admissions = set()
    complete = incomplete = 0
    for seed in range(16):
        library, original = synthetic(seed, 4 + seed % 4, 15 + seed, 8 + seed % 5)
        for generation in range(2):
            budget = 1 if seed % 5 == 0 else 100
            serial = next_generation(library, Settings(seed), original, generation, 1, 1, budget, False)
            sparse = next_generation(library, Settings(seed), original, generation, 1, 1, budget, True)
            assert serial == sparse
            parallel = next_generation(library, Settings(seed), original, generation, 2 + seed % 2,
                                       2 + seed % 7, budget, True)
            assert (serial.population, serial.admissions, serial.attempted, serial.complete) == (
                parallel.population, parallel.admissions, parallel.attempted, parallel.complete)
            assert parallel.attempted <= parallel.evaluated < parallel.attempted + 2 + seed % 7
            assert len({item.alignment for item in serial.population}) == len(serial.population)
            for item in parallel.population:
                validate(item.alignment, library)
                assert item.score == pair_score(item.alignment, library)
            admissions.update(stage for _, stage in serial.admissions)
            complete += serial.complete
            incomplete += not serial.complete
            if not serial.complete:
                break
            original = serial.population
    assert admissions == {"crossover", "shuffle", "segment"} and complete and incomplete
    return complete, incomplete


def check_eligibility():
    library, pool = synthetic(784, 5, 20, 9)
    elite = max(pool, key=lambda c: Fraction(*c.score))
    varied = [c for c in pool if c.alignment != elite.alignment]
    fake = (Trial(elite, varied[0], varied[1]), Trial(varied[2], varied[3], varied[4]),
            Trial(varied[5], varied[6], varied[7]), Trial(varied[0], None, None), Trial(None, None, None))
    with patch("hga.make_trial", side_effect=fake):
        result = next_generation(library, Settings(), pool, 0, 1, 5, 5, True)
    assert result.complete and result.attempted == 4 and result.evaluated == 5
    assert result.admissions[0] == (1, "segment") and result.admissions[-1] == (4, "crossover")
    assert (1, "shuffle") not in result.admissions and (2, "shuffle") in result.admissions


if __name__ == "__main__":
    print(f"Checked {check_grids()} dense/sparse score and tie-breaking grids")
    print(f"Checked {check_segments()} literal segment tracebacks and independent COFFEE deltas")
    complete, incomplete = check_order()
    check_eligibility()
    print(f"Matched {complete} complete and {incomplete} capped generations and tested dependent shuffle eligibility")
