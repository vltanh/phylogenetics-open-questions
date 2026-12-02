"""Exact finite checks for the signed inverse, crossing sweep and certificates."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from validate_order import quartet_gap, split_weights, strongest_crossing, validate


def distances(n, weights):
    result = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i, j in combinations(range(n), 2):
        value = sum(weight for (a, b), weight in weights.items() if (a < i <= b) != (a < j <= b))
        result[i][j] = result[j][i] = Fraction(value)
    return result


def crosses(left, right):
    a, b = left
    c, d = right
    return a < c < b < d or c < a < d < b


def brute_bottleneck(chords, weights):
    return max(min(weights[a], weights[b]) for a, b in combinations(chords, 2) if crosses(a, b))


def permute(matrix, permutation):
    return [[matrix[a][b] for b in permutation] for a in permutation]


def perturb(matrix, differences):
    result = [row.copy() for row in matrix]
    for (i, j), delta in zip(combinations(range(len(matrix)), 2), differences, strict=True):
        result[i][j] += delta
        result[j][i] += delta
    return result


def main():
    rng = Random(386107)
    inverse = brute = stable = null = 0
    for n in range(4, 12):
        chords = list(combinations(range(n), 2))
        for chord in chords:
            observed = split_weights(distances(n, {chord: 1}))
            assert observed == {entry: int(entry == chord) for entry in chords}
            inverse += 1
        for _ in range(70):
            weights = {entry: Fraction(rng.randrange(-10, 11), 5) for entry in chords}
            assert split_weights(distances(n, weights)) == weights
            a, b = strongest_crossing(n, weights)
            assert crosses(a, b)
            assert min(weights[a], weights[b]) == brute_bottleneck(chords, weights)
            brute += 1

        for _ in range(30):
            weights = {chord: rng.randrange(0, 20) for chord in chords}
            population = distances(n, weights)
            epsilon = Fraction(1)
            perturbed = perturb(population, (rng.randrange(-1, 2) for _ in chords))
            validation = validate(perturbed, epsilon)
            assert not validation.order_failures
            for chord, estimate in validation.weights.items():
                assert abs(estimate - weights[chord]) <= validation.half_width
            a, b = validation.crossing
            assert quartet_gap(population, validation.quartet) >= 2 * min(weights[a], weights[b])
            if brute_bottleneck(chords, weights) > 8 * epsilon:
                assert validation.rejects_additivity
            stable += 1

            tree = {
                (i, j): rng.randrange(1, 10)
                for i, j in chords if i == 0 or j == i + 1
            }
            permutation = rng.sample(range(n), n)
            population = permute(distances(n, tree), permutation)
            perturbed = perturb(population, (rng.randrange(-1, 2) for _ in chords))
            assert not validate(perturbed, epsilon).rejects_additivity
            null += 1

    exact_circular = distances(4, {(0, 2): 9, (1, 3): 10})
    exact_tree = distances(4, {(0, 2): 10})
    for perturbation in product((-1, 0, 1), repeat=6):
        assert validate(perturb(exact_circular, perturbation), 1).rejects_additivity
        for order in permutations(range(4)):
            assert not validate(perturb(permute(exact_tree, order), perturbation), 1).rejects_additivity
    wrongly_ordered = permute(exact_tree, (1, 0, 2, 3))
    verdict = validate(wrongly_ordered, 0)
    assert verdict.order_failures and not verdict.rejects_additivity
    positive_pendants = {(i, i + 1): 1 for i in range(4)}
    positive_pendants[0, 4] = 1
    native = distances(5, {**positive_pendants, (0, 2): 2, (0, 3): 3})
    verdict = validate(permute(native, (0, 1, 3, 4, 2)), 0)
    assert verdict.weights[0, 2] == 3 and verdict.weights[1, 3] == 2
    assert (0, 3) in verdict.order_failures and verdict.gap == 0
    print(f"{inverse} basis columns, {brute} exact signed sweep comparisons")
    print(f"{stable} noisy circular and {null} noisy larger additive arrays")
    print("729 quartet perturbations on a circular alternative and 17,496 on ordered additive arrays")


if __name__ == "__main__":
    main()
