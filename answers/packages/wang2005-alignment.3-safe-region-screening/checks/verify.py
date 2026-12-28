#!/usr/bin/env python3
"""Compare the displacement and cut tests with literal row rotations."""
from itertools import combinations
from random import Random

from screen import (GAP, DisplacementIndex, Rotation, best_damage, certify_no_improving_damage,
                    balanced_flips, cut_bound, directed_gain, exact_best, sharp_or_upper)


def subsets(rows):
    ids = sorted(rows)
    for mask in range(1 << len(ids)):
        yield frozenset(r for bit, r in enumerate(ids) if mask & (1 << bit))


def positions(matrix):
    return [{x: c for c, x in enumerate(row) if x >= 0} for row in matrix]


def score(matrix, library):
    return sum(w * len(set(zip(matrix[i], matrix[j])) & pairs)
               for (i, j), (w, pairs) in library.items())


def damages(matrix, edited, library, region):
    before, after = positions(matrix), positions(edited)
    return any(w > 0 and before[i][x] == before[j][y] and
               region[0] <= before[i][x] < region[1] and after[i][x] != after[j][y]
               for (i, j), (w, pairs) in library.items() for x, y in pairs)


def true_width(matrix):
    return max((c+1 for row in matrix for c, x in enumerate(row) if x >= 0), default=0)


def check_instance(matrix, library, rotation, region, radius):
    index = DisplacementIndex(matrix, library)
    eligible = rotation.eligible(matrix, radius)
    coefficients = index.coefficients(rotation, eligible)
    original = score(matrix, library)
    L = len(matrix[0])
    maxima = {False: None, True: None}
    count = 0
    for selected in subsets(eligible):
        edited = rotation.apply(matrix, selected)
        actual_gain = score(edited, library) - original
        assert actual_gain == directed_gain(coefficients, selected)
        count += 1
        if damages(matrix, edited, library, region):
            for trim in maxima:
                width = true_width(edited) if trim else L
                margin = L*actual_gain - original*(width-L)
                if maxima[trim] is None or margin > maxima[trim]:
                    maxima[trim] = margin
    for trim, expected in maxima.items():
        winner = best_damage(matrix, library, index, rotation, region, original, radius, trim)
        assert (None if winner is None else winner.margin) == expected
        if winner is not None:
            edited = rotation.apply(matrix, winner.rows)
            assert damages(matrix, edited, library, region)
            assert score(edited, library)-original == winner.gain
    certificate = certify_no_improving_damage(matrix, library, index, rotation, region, radius)
    if certificate:
        assert maxima[False] is None or maxima[False] <= 0
    return count


def check_matrices():
    rng = Random(19)
    cases = assignments = 0
    for _ in range(180):
        k, L = rng.randrange(2, 7), rng.randrange(4, 8)
        rows = []
        lengths = []
        for _ in range(k):
            count = rng.randrange(1, L+1)
            row = [GAP]*L
            for residue, column in enumerate(sorted(rng.sample(range(L), count))):
                row[column] = residue
            rows.append(tuple(row))
            lengths.append(count)
        matrix = tuple(rows)
        library = {}
        for i, j in combinations(range(k), 2):
            n = rng.randrange(1, min(lengths[i], lengths[j])+1)
            x, y = sorted(rng.sample(range(lengths[i]), n)), sorted(rng.sample(range(lengths[j]), n))
            library[i, j] = rng.randrange(1, 8), frozenset(zip(x, y))
        inner = []
        for _ in range(16):
            lo = rng.randrange(L-1)
            hi = rng.randrange(lo+2, L+1)
            inner.append(Rotation(lo, hi, rng.randrange(1, hi-lo), bool(rng.randrange(2))))
        for rotation in inner:
            first = rng.randrange(L)
            region = first, rng.randrange(first+1, L+1)
            assignments += check_instance(matrix, library, rotation, region, rng.randrange(1, 5))
            cases += 1
    return cases, assignments


def check_signed_cuts():
    rng = Random(122)
    for _ in range(900):
        k = rng.randrange(2, 9)
        a = [[0 if i == j else rng.randrange(-5, 6) for j in range(k)] for i in range(k)]
        fixed = {i: rng.randrange(2) for i in range(k) if rng.randrange(4) == 0}
        forced_in = {i for i, bit in fixed.items() if bit}
        free = set(range(k)) - fixed.keys()
        expected = max(directed_gain(a, selected | forced_in) for selected in subsets(free))
        value, chosen = exact_best(a, fixed)
        assert value == expected == directed_gain(a, chosen)
        assert all((i in chosen) == bool(bit) for i, bit in fixed.items())
        upper, _ = cut_bound(a, fixed, allow_upper=True)
        assert upper >= value
        bound, _ = sharp_or_upper(a, fixed)
        assert bound >= value
        flips = balanced_flips(a, fixed)
        if flips is not None:
            assert bound == value


def check_full_support():
    for t in (1, 2, 6, 25, 100, 250):
        matrix = (tuple(range(t+2))+(GAP,), tuple(range(t+3)))
        pairs = frozenset([(i, i) for i in range(t)] + [(t, t+1), (t+1, t+2)])
        library = {(0, 1): (1, pairs)}
        rotation = Rotation(t-1, t+3, 1, False)
        index = DisplacementIndex(matrix, library)
        score0 = score(matrix, library)
        witness = best_damage(matrix, library, index, rotation, (0, t), score0, 3)
        assert score0 == t and witness.rows == frozenset({0}) and witness.gain == 1
        assert witness.length == t+3 and witness.margin > 0
        assert not certify_no_improving_damage(matrix, library, index, rotation, (0, t), 3)


def check_length_only_improves():
    matrix = ((GAP, 0, 1, 2), (0, 1, 2, GAP))
    library = {(0, 1): (1, frozenset({(0, 1), (2, 2)}))}
    rotation = Rotation(0, 4, 1, True)
    ix = DisplacementIndex(matrix, library)
    assert best_damage(matrix, library, ix, rotation, (1, 2), 1).margin == 0
    picked = best_damage(matrix, library, ix, rotation, (1, 2), 1, trim=True)
    assert (picked.gain, picked.length, picked.margin) == (0, 3, 1)


def check_recoding():
    k = 16
    a = [[1 if (i < 8) != (j < 8) else 0 for j in range(k)] for i in range(k)]
    flips = balanced_flips(a, {})
    assert flips in (frozenset(range(8)), frozenset(range(8, 16)))
    value, rows = exact_best(a, {})
    assert value == directed_gain(a, rows) == 64
    triangle = [[int(i != j) for j in range(3)] for i in range(3)]
    assert balanced_flips(triangle, {}) is None
    assert exact_best(triangle, {})[0] == 2


def check_regular_family():
    k = 24
    matrix = ((GAP, 0, 1, 2),) * k
    support = frozenset({(0,0), (1,1), (2,2)})
    library = {(i, j): (1, support) for i, j in combinations(range(k), 2)}
    rotation = Rotation(0, 4, 1, True)
    index = DisplacementIndex(matrix, library)
    assert certify_no_improving_damage(matrix, library, index, rotation, (1, 2), 3)
    best = exact_best(index.coefficients(rotation, set(range(k))), {0: 1, 1: 0})
    assert best[0] == -3*(k-1)
    print(f"One regular cut screened {2**k-2:,} nonempty proper row subsets in the 24-row fixture.")


def main():
    cases, assignments = check_matrices()
    check_signed_cuts()
    check_full_support()
    check_length_only_improves()
    check_regular_family()
    check_recoding()
    print(f"{cases} literal rotation families and {assignments} row subsets passed.")
    print("900 signed cuts and upper bounds, six perfect-window counterexamples and a terminal-trim example passed.")


if __name__ == "__main__":
    main()
