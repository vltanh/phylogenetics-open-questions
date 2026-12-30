"""Independent small-instance checks for normalized alignment scores."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

from solver import (best_for_threshold, counts, error_bound, exact_best, expand_problem,
                    replicate_path, require_coadvance, restrict_path, round_representatives)


def literal_paths(lengths):
    def visit(x):
        if x == lengths:
            yield []
            return
        offered = [i for i, n in enumerate(lengths) if x[i] < n]
        for amount in range(1, len(offered) + 1):
            for active in combinations(offered, amount):
                y = tuple(used + (i in active) for i, used in enumerate(x))
                mask = sum(1 << k for k in active)
                for rest in visit(y):
                    yield [mask] + rest

    return visit((0,) * len(lengths))


def literal_pairs(lengths, library, path):
    sequence_positions = list(range(len(lengths)))
    next_pos = [0] * len(lengths)
    columns = []
    for mask in path:
        col = tuple(next_pos[i] if mask & (1 << i) else None for i in sequence_positions)
        for i, entry in enumerate(col):
            next_pos[i] += entry is not None
        columns.append(col)
    assert tuple(next_pos) == lengths
    pairs = {}
    for i, j in combinations(sequence_positions, 2):
        valid_columns = [(col[i], col[j]) for col in columns
                         if col[i] is not None or col[j] is not None]
        hits = sum(pair in library.get((i, j), ()) for pair in valid_columns)
        pairs[i, j] = hits, len(valid_columns)
    return pairs


def literal_ratio(P, path):
    lengths, library, weights = P
    scored = literal_pairs(lengths, library, path)
    numerator = sum(w * scored[p][0] for p, w in weights.items())
    denominator = sum(w * scored[p][1] for p, w in weights.items())
    return numerator / Fraction(denominator)


def single_library(i, j, rng):
    p, q = 0, 0
    matched = set()
    while p < i and q < j:
        choice = rng.randrange(3)
        if choice == 0:
            matched.add((p, q))
        p += choice != 1
        q += choice != 2
    return matched


def verify_ratio():
    rng = Random(71122)
    count = 0
    for k in range(2, 5):
        for _ in range(24):
            lengths = tuple(1 + rng.randrange(2) for _ in range(k))
            library = {(i, j): single_library(lengths[i], lengths[j], rng)
                       for i, j in combinations(range(k), 2)}
            weights = {pair: Fraction(1 + rng.randrange(8), 1 + rng.randrange(5))
                       for pair in library}
            pair = lengths, library, weights
            legal = list(literal_paths(lengths))
            opt = max(literal_ratio(pair, path) for path in legal)
            score, path = exact_best(*pair)
            assert opt == score == literal_ratio(pair, path)
            capped = max(literal_ratio(pair, path) for path in legal if len(path) < sum(lengths))
            bound_score, bound_path = exact_best(*pair, source_bound=True)
            assert len(bound_path) < sum(lengths)
            assert opt == capped == bound_score == literal_ratio(pair, bound_path)
            for candidate in legal:
                assert counts(lengths, library, candidate) == literal_pairs(lengths, library, candidate)
            count += len(legal)
    print(f"72 exact ratio optima on both chromosome domains and {count} chromosome pair counts checked")


def verify_round():
    lengths = (1, 1, 1)
    lib = {(0, 1): {(0, 0)}, (0, 2): set(), (1, 2): {(0, 0)}}
    weights = {(0, 1): Fraction(3, 2), (0, 2): Fraction(2, 7), (1, 2): Fraction(1, 6)}
    cases = count = 0
    base = lengths, lib, weights
    baseline = max(literal_ratio(base, path) for path in literal_paths(lengths))
    for classes in ((0, 1, 2), (1, 0, 2, 1), (2, 0, 1, 0, 1)):
        expanded = expand_problem(*base, classes)
        paths = list(literal_paths(expanded[0]))
        assert max(literal_ratio(expanded, path) for path in paths) == baseline
        assert exact_best(*expanded)[0] == baseline
        for path in literal_paths(lengths):
            assert literal_ratio(expanded, replicate_path(path, classes)) == literal_ratio(base, path)
        for path in paths:
            score = literal_ratio(expanded, path)
            reps = round_representatives(classes, weights, literal_pairs(*expanded[:2], path))
            projection = restrict_path(path, reps)
            assert literal_ratio(base, projection) >= score
            repaired = require_coadvance(lengths, projection)
            assert len(repaired) < sum(lengths) and literal_ratio(base, repaired) >= score
            count += 1
            if score == baseline:
                groups = [[i for i, c in enumerate(classes) if c == a] for a in range(len(lengths))]
                for chosen in product(*groups):
                    assert literal_ratio(base, restrict_path(path, chosen)) == baseline
                    cases += 1
    print(f"Rounded {count} expanded chromosomes and checked {cases} projections of expanded optima")


def verify_printed_cap():
    lengths = (1, 1)
    base = lengths, {}, {(0, 1): 1}
    classes = (0, 0, 1)
    problem = expand_problem(*base, classes)
    shared_copies_only = [3, 4]
    assert len(shared_copies_only) < sum(problem[0])
    assert literal_ratio(problem, shared_copies_only) == 0
    selection = round_representatives(classes, base[2], literal_pairs(*problem[:2], shared_copies_only))
    projection = restrict_path(shared_copies_only, selection)
    assert len(projection) == sum(lengths)
    repaired = require_coadvance(lengths, projection)
    assert len(repaired) < sum(lengths) and literal_ratio(base, repaired) == 0
    print("Zero-score projection requires the printed-cap repair in the two-copy instance")


def verify_rank_reversal():
    representative_rows = ("AAAB", "AABB", "ABCC")
    lengths = tuple(map(len, representative_rows))
    library = {p: {(i, i) for i in range(4)} for p in combinations(range(3), 2)}
    weights = {p: sum(x == y for x, y in zip(representative_rows[p[0]], representative_rows[p[1]]))
               for p in library}
    X, Y = [3] * 4 + [4] * 4, [1] * 4 + [6] * 4
    base = lengths, library, weights
    assert literal_ratio(base, X) == Fraction(3, 7)
    assert literal_ratio(base, Y) == Fraction(1, 9)
    classes = [0, 1, 2, 2, 2, 2]
    balanced = expand_problem(*base, classes)
    X_full = replicate_path(X, classes)
    Y_full = replicate_path(Y, classes)
    assert literal_ratio(balanced, X_full) > literal_ratio(balanced, Y_full)
    ordinary_rows = [representative_rows[c] for c in classes]
    ordinary_lib = {p: {(i, i) for i in range(4)} for p in combinations(range(6), 2)}
    ordinary_weights = {p: sum(a == b for a, b in zip(ordinary_rows[p[0]], ordinary_rows[p[1]]))
                        for p in ordinary_lib}
    ordinary = balanced[0], ordinary_lib, ordinary_weights
    assert literal_ratio(ordinary, X_full) == Fraction(27, 43)
    assert literal_ratio(ordinary, Y_full) == Fraction(2, 3)
    print("Verified rank reversal under ordinary COFFEE and invariance with divided class weights")


def verify_noise():
    rng = Random(28136)
    witness_equality = False
    count = 0
    for _ in range(30):
        lengths = tuple(1 + rng.randrange(2) for _ in range(3))
        fixed = {(i, j): single_library(lengths[i], lengths[j], rng)
                 for i, j in combinations(range(3), 2)}
        noisy = {(i, j): single_library(lengths[i], lengths[j], rng)
                 for i, j in combinations(range(3), 2)}
        weights = {p: Fraction(1 + rng.randrange(10), 1 + rng.randrange(10)) for p in fixed}
        eps = error_bound(lengths, fixed, noisy, weights)
        true_best = exact_best(lengths, fixed, weights)[0]
        _, guessed = exact_best(lengths, noisy, weights)
        assert true_best - literal_ratio((lengths, fixed, weights), guessed) <= 2 * eps
        for path in literal_paths(lengths):
            left, right = literal_ratio((lengths, fixed, weights), path), literal_ratio((lengths, noisy, weights), path)
            assert abs(left - right) <= eps
            witness_equality |= eps > 0 and abs(left - right) == eps
            count += 1
    assert witness_equality
    print(f"Uniform library perturbation bound checked on {count} paths with equality attained for a positive bound")


def verify_threshold():
    lengths = (2, 2, 2)
    lib = {(0, 1): {(0, 0)}, (0, 2): {(1, 0)}, (1, 2): {(0, 1)}}
    weights = {(0, 1): 3, (0, 2): 4, (1, 2): 7}
    all_pairs = [literal_pairs(lengths, lib, p) for p in literal_paths(lengths)]
    for i in range(17):
        price = Fraction(i, 16)
        slack, path = best_for_threshold(lengths, lib, weights, price)
        expected = max(sum(weights[p] * (price.denominator * h - price.numerator * d)
                           for p, (h, d) in stats.items()) for stats in all_pairs)
        assert slack == expected
        assert (literal_ratio((lengths, lib, weights), path) >= price) == (slack >= 0)
    print("17 rational threshold maximizations independently checked")


if __name__ == "__main__":
    verify_ratio()
    verify_round()
    verify_printed_cap()
    verify_rank_reversal()
    verify_noise()
    verify_threshold()
