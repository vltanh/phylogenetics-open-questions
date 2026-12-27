"""Check exact outcome probabilities against direct seed-path enumeration."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from solve import exact_outcomes, initial_state


def pair(a, b):
    return tuple(sorted((a, b)))


def canonical_split(side, leaves):
    return min((tuple(sorted(part)) for part in (side, leaves - side)),
               key=lambda xs: (len(xs), xs))


def direct_outcomes(leaves, original, variance, method, margin):
    result = Counter()

    def visit(blocks, distances, variances, splits, certified, probability):
        active = tuple(sorted(blocks))
        size = len(active)
        if size == 3:
            result[frozenset(splits), certified] += probability
            return
        edges = list(combinations(active, 2))
        allowed = []
        if margin is not None:
            for a, b in edges:
                other = (c for c in active if c not in (a, b))
                if all(original[a, b] + original[c, d] + margin <
                       min(original[pair(a, c)] + original[pair(b, d)],
                           original[pair(a, d)] + original[pair(b, c)])
                       for c, d in combinations(other, 2)):
                    allowed.append((a, b))
        certified = certified and bool(allowed)
        row = {a: sum(distances[pair(a, b)] for b in active if b != a) for a in active}
        permitted = allowed or edges
        score = {(a, b): (size - 2) * distances[a, b] - row[a] - row[b] for a, b in permitted}
        successor = {a: min((p for p in permitted if a in p), key=lambda p: (score[p], p))
                     for a in active if any(a in p for p in permitted)}
        for start in successor:
            at = start
            visited = set()
            while True:
                chosen = successor[at]
                target = next(v for v in chosen if v != at)
                if successor[target] == chosen:
                    break
                assert at not in visited
                visited.add(at)
                at = target
            a, b = chosen
            other = [c for c in active if c not in chosen]
            v = variances[a, b]
            c0 = sum(variances[pair(b, k)] for k in other)
            c2 = len(other) * v
            c1 = sum(variances[pair(a, k)] for k in other) - c0 - c2
            objective = lambda t: c0 + c1 * t + c2 * t**2
            weights = [Fraction(1, 2)] if method == 'nj' else [Fraction(0), Fraction(1)]
            if method == 'bionj':
                if c2 > 0 and 0 <= -c1 / (2 * c2) <= 1:
                    weights.append(-c1 / (2 * c2))
                if c2 == 0 and c1 == 0:
                    weights = [Fraction(1, 2)]
            t = min(weights, key=objective)
            for test_weight in (Fraction(k, 8) for k in range(9)):
                assert method == 'nj' or objective(t) <= objective(test_weight)
            dap = (distances[a, b] + (row[a] - row[b]) / (size - 2)) / 2
            dbp = distances[a, b] - dap
            reduced_d = {(i, j): distances[i, j] for i, j in edges if b not in (i, j)}
            reduced_v = {(i, j): variances[i, j] for i, j in edges if b not in (i, j)}
            for k in other:
                reduced_d[pair(a, k)] = t * (distances[pair(a, k)] - dap) + (
                    1 - t) * (distances[pair(b, k)] - dbp)
                reduced_v[pair(a, k)] = t * variances[pair(a, k)] + (
                    1 - t) * variances[pair(b, k)] - t * (1 - t) * v
            next_blocks = {k: labels for k, labels in blocks.items() if k != b}
            next_blocks[a] = blocks[a] | blocks[b]
            added = canonical_split(next_blocks[a], leaves)
            visit(next_blocks, reduced_d, reduced_v, splits | {added}, certified,
                  probability / len(successor))

    visit({a: {a} for a in leaves}, original, variance, set(), True, Fraction(1))
    return result


def check_half_edge_boundary():
    leaves = (0, 1, 2, 3)
    edges = tuple(combinations(leaves, 2))
    first = {edge: Fraction(2 if edge in {(0, 1), (2, 3)} else 3) for edge in edges}
    second = {edge: Fraction(2 if edge in {(0, 2), (1, 3)} else 3) for edge in edges}
    midpoint = {edge: (first[edge] + second[edge]) / 2 for edge in edges}
    assert all(max(abs(midpoint[e] - exact[e]) for e in edges) == Fraction(1, 2)
               for exact in (first, second))
    fits = exact_outcomes(initial_state(leaves, midpoint), margin=0)
    assert all(not certified for _, certified in fits)


def verify():
    rng = Random(18691)
    for size in range(4, 7):
        leaves = set(range(size))
        edges = tuple(combinations(sorted(leaves), 2))
        matrices = [dict.fromkeys(edges, Fraction(1))]
        matrices += [{edge: Fraction(rng.randint(-1, 9), 2) for edge in edges} for _ in range(9)]
        for distances in matrices:
            variances = {edge: Fraction(rng.randint(-4, 4), 2) for edge in edges}
            state = initial_state(leaves, distances, variances)
            for method in ('nj', 'bionj'):
                for margin in (None, Fraction(0), Fraction(1)):
                    reference = direct_outcomes(leaves, distances, variances, method, margin)
                    actual = exact_outcomes(state, method, margin)
                    assert actual == reference and sum(actual.values()) == 1
    check_half_edge_boundary()
    print("Direct seed-path enumeration agrees with exact basin frequencies and guarded outcomes.")


if __name__ == '__main__':
    verify()
