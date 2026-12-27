"""Exact synthetic checks against full path and contact-subset enumeration."""

from itertools import combinations, product
from math import isclose, log
from random import Random

from contact_align import (MOVES, alignment_score, frontiers, optimal_alignment,
                           optimal_trim, profile_scores, pruning_bound)


def all_paths(m, n):
    if m == 0 and n == 0:
        yield ()
    for move in MOVES:
        i, j = move
        if i <= m and j <= n:
            for suffix in all_paths(m - i, n - j):
                yield (move,) + suffix


def brute_trim(length, weights, width):
    edges = tuple(weights)
    optimum = 0
    for bits in product((False, True), repeat=len(edges)):
        retained = {edge: weights[edge] for edge, bit in zip(edges, bits) if bit}
        if max(map(len, frontiers(length, retained))) <= width:
            optimum = max(optimum, sum(retained.values()))
    return optimum


def random_map(length, randomizer, signed):
    return {p: (randomizer.randint(-3, 4) if signed else randomizer.randint(1, 4))
            for p in combinations(range(length), 2) if randomizer.random() < 0.7}


def verify_adjustment():
    left = [[1.0, 0.0], [0.0, 1.0]]
    right = [[1.0, 0.0], [0.0, 1.0]]
    f, g = [0.6, 0.4], [0.7, 0.3]
    original = [[0.25, 0.25], [0.25, 0.25]]
    assert all(isclose(x, 0.0, abs_tol=1e-12)
               for row in profile_scores(left, right, f, g, original) for x in row)
    original = [[0.4, 0.1], [0.1, 0.4]]
    score = profile_scores(left, right, [0.5, 0.5], [0.5, 0.5], original)
    assert isclose(score[0][0], log(1.6))
    assert isclose(score[0][1], log(0.4))
    adjusted = profile_scores(left, right, f, g, original)
    assert not isclose(adjusted[0][1], adjusted[1][0])
    assert isclose(adjusted[0][0] + adjusted[1][1]
                   - adjusted[0][1] - adjusted[1][0], log(16), abs_tol=1e-10)


def main():
    randomizer = Random(20261203)
    path_checks = trim_checks = 0
    for index in range(100):
        m, n = randomizer.randint(1, 5), randomizer.randint(1, 5)
        signed = index < 35
        a = random_map(m, randomizer, signed)
        b = random_map(n, randomizer, signed)
        match = [[randomizer.randint(-6, 6) for _ in range(n)] for _ in range(m)]
        opening, extension = randomizer.randint(0, 4), randomizer.randint(0, 4)
        scale = randomizer.randint(0, 4)
        arguments = match, a, b, opening, extension, scale
        actual, path = optimal_alignment(*arguments)
        paths = list(all_paths(m, n))
        assert actual == alignment_score(path, *arguments)
        assert actual == max(alignment_score(candidate, *arguments) for candidate in paths)
        path_checks += len(paths)
        if signed:
            continue

        wa, wb = randomizer.randint(0, m), randomizer.randint(0, n)
        sparse_a, sparse_b = optimal_trim(m, a, wa), optimal_trim(n, b, wb)
        assert max(map(len, frontiers(m, sparse_a))) <= wa
        assert max(map(len, frontiers(n, sparse_b))) <= wb
        assert sum(sparse_a.values()) == brute_trim(m, a, wa)
        assert sum(sparse_b.values()) == brute_trim(n, b, wb)
        trim_checks += 2
        sparse_args = match, sparse_a, sparse_b, opening, extension, scale
        sparse_score, sparse_path = optimal_alignment(*sparse_args)
        bound = pruning_bound(a, b, sparse_a, sparse_b, scale)
        assert all(0 <= alignment_score(candidate, *arguments)
                   - alignment_score(candidate, *sparse_args) <= bound for candidate in paths)
        assert alignment_score(sparse_path, *arguments) <= actual <= sparse_score + bound

    star = {(0, i): i for i in range(1, 31)}
    assert max(map(len, frontiers(31, star))) == 1
    assert len(star) == 30
    verify_adjustment()
    print(f"Verified 100 optimum scores against {path_checks} complete paths, "
          f"{trim_checks} optimal prunings and the objective loss certificates.")


if __name__ == "__main__":
    main()
