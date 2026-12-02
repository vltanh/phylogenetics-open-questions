"""Independent exact checks for signed reversal projections and quartet laws."""

from collections import Counter
from fractions import Fraction as F
from json import dumps
from random import Random

from semigroup import (
    continuous_tree, focal_projection, genome_kernel, intervals, invert, invert_position,
    pattern_probability, position_matrix, quartet_score, quartet_tree, stationary_error,
    surrogate_kernel, tagged_kernel,
)


def one_event(size, word):
    """Reverse the block specified by a pair of circular cuts, not the anchor."""
    destinations = []
    for cut1 in range(size + 1):
        for cut2 in range(cut1 + 1, size + 1):
            new = list(word)
            for j in range(cut1, cut2):
                new[j] = -word[cut1 + cut2 - 1 - j]
            destinations.append(tuple(new))
    return destinations


def observation_law(size, steps, condition):
    g = genome_kernel(size)
    targets = [x for x in g.states if x[0] == condition]
    return {
        y: sum(g.discrete(tuple(int(x[0] == y) for x in g.states), steps)[g.index[x]] for x in targets) / len(targets)
        for y in surrogate_kernel(size).states
    }


def verify_projection(counters):
    for size in range(2, 5):
        g = genome_kernel(size)
        model = surrogate_kernel(size)
        tags = tuple(range(1, min(size, 3) + 1))
        for word in g.states:
            prior = focal_projection(word, tags)
            source = Counter(one_event(size, word))
            assert source == Counter(invert(word, i, j) for i, j in intervals(size))
            step = Counter()
            for observed, count in source.items():
                step[focal_projection(observed, tags)] += count
            assert step == Counter(tuple(invert_position(p, i, j) for p in prior)
                                   for i, j in intervals(size))
            absolute = Counter(abs(x[0]) for x in one_event(size, word))
            assert all(absolute[j] == 1 for j in range(1, size + 1) if j != abs(word[0]))
            counters["full_genome_lumpability_checks"] += 1
        for observed in model.states:
            value = observation_law(size, 1, observed)
            assert value == {model.states[j]: p for j, p in model.rows[model.index[observed]]}
            counters["stationary_one_event_rows"] += 1

    size = 3
    full = genome_kernel(size)
    actual = observation_law(size, 2, 1)
    surrogate = surrogate_kernel(size)
    row = {g: surrogate.discrete(tuple(int(x == g) for x in surrogate.states), 2)[surrogate.index[1]]
           for g in surrogate.states}
    assert actual != row
    assert actual[1] - row[1] == F(1, 36)
    assert actual[-1] - row[-1] == -F(1, 36)
    assert all(actual[g] == row[g] for g in surrogate.states if abs(g) != 1)

    for size in range(2, 16):
        matrix = position_matrix(size)
        for i in range(1, size + 1):
            count = Counter(abs(invert_position(i, a, b)) for a, b in intervals(size) if a <= i <= b)
            assert [count[j] for j in range(1, size + 1)] == list(matrix[i - 1])
            assert sum(matrix[i - 1]) == i * (size + 1 - i)
            counters["signed_position_matrix_rows"] += 1
    single = tagged_kernel(3, 1)
    sign = tuple(int(s[0] == 1) - int(s[0] == -1) for s in single.states)
    for k in range(15):
        actual = single.discrete(sign, k)[single.index[(1,)]]
        expected = F(1, 2) * F(1, 2)**k + F(1, 3) * F(1, 3)**k + F(1, 6) * F(-1, 6)**k
        assert actual == expected
        counters["four_gene_spectral_checks"] += 1


def scalar_coefficient(parameter, time, last):
    weights = [F(1)]
    for j in range(1, last + 1):
        weights.append(weights[-1] * time / j)
    return sum(weight * parameter**k for k, weight in enumerate(weights)) / sum(weights)


def verify_tree(counters):
    random = Random(19991)
    pairings = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    durations = (F(1, 800), F(1, 600), F(1, 700), F(1, 500))
    internal_length = F(1, 200)
    last = 16
    size = 3
    full = genome_kernel(size)
    model = surrogate_kernel(size)
    for i in range(24):
        symptoms = tuple(random.choice(model.states) for _ in range(4))
        root = None if i % 2 else random.choice(full.states)
        tree = quartet_tree(pairings[i % 3], durations, internal_length)
        weights = {i: tuple(int(s[0] == g) for s in full.states) for i, g in enumerate(symptoms)}
        target = continuous_tree(full, tree, weights, root, last)
        assert target == pattern_probability(size, tree, symptoms, root, last)
        counters["tagged_tree_probability_checks"] += 1

    rate = F(1, 6)
    attenuation = prod_exact(scalar_coefficient(1 - (size + 1) * rate, d, last) for d in durations)
    internal_even = scalar_coefficient(1 - size * rate, internal_length, last)
    total = sum(durations) + internal_length
    separation = F(2, size) * attenuation * (1 - internal_even)
    assert separation > 4 * total**2
    quarter = []
    for model_split in pairings:
        tree = quartet_tree(model_split, durations, internal_length)
        summary = []
        for query in pairings:
            target, target_error = quartet_score(full, tree, lambda x: x[0], query, last=last)
            approx, approx_error = quartet_score(model, tree, int, query, last=last)
            assert abs(target - approx) <= 2 * total**2 + target_error + approx_error
            if model_split == query:
                assert approx == 0
            else:
                assert abs(approx) == separation
            summary.append(abs(target))
            counters["quartet_formula_checks"] += 1
        assert min(range(3), key=summary.__getitem__) == pairings.index(model_split)
        quarter.append([float(x) for x in summary])
    return quarter


def prod_exact(values):
    result = F(1)
    for v in values:
        result *= v
    return result


def replay():
    counters = Counter()
    verify_projection(counters)
    quartet = verify_tree(counters)
    pair_errors = {}
    for time in (1, 4, 8, 9, 12, 24):
        improved, best_jc, error = stationary_error(3, F(time))
        if time <= 8:
            assert improved + 2 * error < best_jc
        else:
            assert best_jc + 2 * error < improved
        pair_errors[str(time)] = [float(improved), float(best_jc), float(error)]
    return {**counters, "four_gene_pair_errors": pair_errors,
            "normalized_four_gene_quartet_contrasts": quartet}


if __name__ == "__main__":
    print(dumps(replay(), indent=2))
