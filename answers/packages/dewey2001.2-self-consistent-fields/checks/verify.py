"""Exact checks for center projections, arbitrary gap runs, and partition bounds."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


@cache
def alignments(lengths):
    if not any(lengths):
        return ((),)
    result = []
    for col in product((0, 1), repeat=len(lengths)):
        if any(col) and all(a <= b for a, b in zip(col, lengths)):
            remaining = tuple(b - a for a, b in zip(col, lengths))
            result.extend((col,) + rest for rest in alignments(remaining))
    return tuple(result)


def project(path, i, j):
    return tuple((col[i], col[j]) for col in path if col[i] or col[j])


def lift(paths, m):
    width = 1 + len(paths)
    parts = []
    for path in paths:
        insertions, matched = [0] * (m + 1), []
        for center, child in path:
            if center:
                matched.append(child)
            else:
                insertions[len(matched)] += 1
        parts.append((insertions, matched))
    result = []
    for k in range(m + 1):
        for i, (insertions, _) in enumerate(parts, 1):
            col = tuple(int(j == i) for j in range(width))
            result.extend([col] * insertions[k])
        if k < m:
            result.append((1,) + tuple(matches[k] for _, matches in parts))
    return tuple(result)


def gap_factor(move, length):
    # A nonlinear directional penalty, including length-one gaps.
    gap_open = 2 if move == (1, 0) else 3
    return Fraction(1, gap_open + length**2)


def match_factor(i, j):
    return Fraction(2 + (3 * i + 2 * j) % 4, 3)


def weight(path, match_weight=match_factor):
    i = j = step = 0
    score = Fraction(1)
    while step < len(path):
        move = path[step]
        length = 1
        if move == (1, 1):
            score *= match_weight(i, j)
        else:
            while step + length < len(path) and path[step + length] == move:
                length += 1
            score *= gap_factor(move, length)
        step += length
        i += length * move[0]
        j += length * move[1]
    return score


def row_dp(m, n, match_weight=match_factor):
    initial = (0, 0, (0, 0))
    arcs = {}
    forward = defaultdict(Fraction, {initial: Fraction(1)})
    for i in range(m + 1):
        for j in range(n + 1):
            for last in ((0, 0), (1, 0), (0, 1), (1, 1)):
                u = i, j, last
                if not forward[u]:
                    continue
                moves = []
                if i < m and j < n:
                    moves.append(((i + 1, j + 1, (1, 1)), match_weight(i, j)))
                for move, limit in [((1, 0), m - i), ((0, 1), n - j)]:
                    if move != last:
                        for k in range(1, limit + 1):
                            v = i + k * move[0], j + k * move[1], move
                            moves.append((v, gap_factor(move, k)))
                arcs[u] = moves
                for v, score in moves:
                    forward[v] += forward[u] * score

    @cache
    def suffix(u):
        if u[:2] == (m, n):
            return Fraction(1)
        return sum(score * suffix(v) for v, score in arcs[u])

    normalizer = suffix(initial)
    marginals = defaultdict(Fraction)
    for u, moves in arcs.items():
        for v, score in moves:
            if v[2] == (1, 1):
                marginals[u[0], u[1]] += forward[u] * score * suffix(v) / normalizer
    return normalizer, dict(marginals)



def marginals_of(paths, law):
    result = defaultdict(Fraction)
    for path, mass in zip(paths, law):
        center = row = 0
        for a, b in path:
            if a and b:
                result[center, row] += mass
            center += a
            row += b
    return {key: value for key, value in result.items() if value}


def check_arithmetic():
    center = 2
    lengths = (1, 3)
    paths = [alignments((center, n)) for n in lengths]

    def score(i, j):
        return 1 + Fraction((i + j + 1) % 2, 8)

    def update(laws):
        result = []
        for i, (n, row_paths) in enumerate(zip(lengths, paths)):
            neighbors = marginals_of(paths[1 - i], laws[1 - i])

            def field(s, x):
                other = 1 + sum(
                    prob * (score(x, y) - 1)
                    for (slot, y), prob in neighbors.items() if slot == s
                )
                return (score(x, s) + other) / 2

            weights = [weight(path, field) for path in row_paths]
            normalizer = sum(weights)
            law = tuple(value / normalizer for value in weights)
            assert row_dp(center, n, field) == (normalizer, marginals_of(row_paths, law))
            result.append(law)
        return result

    def distance(left, right):
        return max(sum(abs(a - b) for a, b in zip(p, q)) / 2 for p, q in zip(left, right))

    left = [tuple(Fraction(i == 0) for i in range(len(row))) for row in paths]
    right = [tuple(Fraction(i + 1 == len(row)) for i in range(len(row))) for row in paths]
    for _ in range(3):
        next_left, next_right = update(left), update(right)
        assert distance(next_left, next_right) <= distance(left, right) / 16
        left, right = next_left, next_right


def main():
    for m, n in product(range(4), repeat=2):
        paths = alignments((m, n))
        total = sum(weight(path) for path in paths)
        expected = defaultdict(Fraction)
        for path in paths:
            i = j = 0
            for a, b in path:
                if a and b:
                    expected[i, j] += weight(path) / total
                i += a
                j += b
        assert row_dp(m, n) == (total, dict(expected))

    for m, a, b in product(range(3), repeat=3):
        full = alignments((m, a, b))
        fibers = Counter((project(path, 0, 1), project(path, 0, 2)) for path in full)
        expected = set(product(alignments((m, a)), alignments((m, b))))
        assert fibers.keys() == expected
        surrogate = Fraction(0)
        for paths, cardinality in fibers.items():
            canonical = lift(paths, m)
            assert tuple(project(canonical, 0, i) for i in (1, 2)) == paths
            assert cardinality <= 4 ** (a + b)
            pair = project(canonical, 1, 2)
            s = t = 0
            matches = Fraction(1)
            for i, j in pair:
                if i and j:
                    matches *= match_factor(s, t)
                s += i
                t += j
            surrogate += weight(paths[0]) * weight(paths[1]) * matches
        full_weight = sum(
            prod(weight(project(path, i, j)) for i, j in ((0, 1), (0, 2), (1, 2)))
            for path in full
        )
        gap_lower = Fraction(1, 3 + max(a, b) ** 2) ** (a + b)
        upper_matches = Fraction(5, 3) ** min(a, b)
        assert gap_lower * surrogate <= full_weight
        assert full_weight <= 4 ** (a + b) * upper_matches * surrogate
    check_arithmetic()
    print("Matched exact pair partitions and match marginals on 16 length pairs.")
    print("Checked all fibers, canonical lifts and partition bounds on 27 length triples.")
    print("Verified three arithmetic-field sweeps and the variation bound on unequal rows.")


if __name__ == "__main__":
    main()
