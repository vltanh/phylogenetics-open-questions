"""Exact finite checks for copied cuts and the quartet rank criterion."""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def words(k, size):
    return list(product(range(k), repeat=size))


def rank(matrix):
    data = [list(map(Fraction, row)) for row in matrix if any(row)]
    if not data:
        return 0
    span = 0
    for col in range(len(data[0])):
        pivot = next((i for i in range(span, len(data)) if data[i][col]), None)
        if pivot is None:
            continue
        data[span], data[pivot] = data[pivot], data[span]
        for j in range(span + 1, len(data)):
            if data[j][col]:
                ratio = data[j][col] / data[span][col]
                for k in range(col, len(data[j])):
                    data[j][k] -= ratio * data[span][k]
        span += 1
        if span == len(data):
            break
    return span


def check_cuts(k, fibres, values):
    arity = len(fibres)
    checked = 0
    for mask in range(1, 2**arity - 1):
        left = tuple(i for i in range(arity) if mask & (1 << i))
        right = tuple(i for i in range(arity) if not mask & (1 << i))
        sources_left = {fibres[i] for i in left}
        sources_right = {fibres[i] for i in right}
        shared = tuple(sorted(sources_left & sources_right))
        private_left = tuple(sorted(sources_left - sources_right))
        private_right = tuple(sorted(sources_right - sources_left))

        copied = {}
        for source, coefficient in values.items():
            row = tuple(source[fibres[i]] for i in left)
            col = tuple(source[fibres[i]] for i in right)
            copied[row, col] = coefficient

        predicted = {}
        block_rank = 0
        for shared_assignment in words(k, len(shared)):
            fixed = dict(zip(shared, shared_assignment))
            block = []
            for left_assignment in words(k, len(private_left)):
                at_left = fixed | dict(zip(private_left, left_assignment))
                row = tuple(at_left[fibres[i]] for i in left)
                block_row = []
                for right_assignment in words(k, len(private_right)):
                    at_right = fixed | dict(zip(private_right, right_assignment))
                    col = tuple(at_right[fibres[i]] for i in right)
                    assignment = at_left | at_right
                    entry = values[tuple(assignment[i] for i in range(len(assignment)))]
                    block_row.append(entry)
                    predicted[row, col] = entry
                block.append(block_row)
            block_rank += rank(block)
        assert copied == predicted
        matrix = [[copied.get((row, col), 0) for col in words(k, len(right))]
                  for row in words(k, len(left))]
        assert rank(matrix) == block_rank
        checked += 1
    return checked


def channels(k, count, rng):
    """Generate positive invertible matrices with a common column sum per matrix."""
    result = []
    for _ in range(count):
        p = rng.sample(range(k), k)
        diagonal = rng.randrange(1, 7)
        # Dividing by k + diagonal yields the stochastic matrix.
        result.append([[1 + diagonal * (i == p[j]) for j in range(k)] for i in range(k)])
    return result


def quartet_rank(k, fibres, weights, four, channel):
    u, v, w, z = four
    output = words(k, 2)
    matrix = []
    for a, b in output:
        row = []
        for c, d in output:
            row.append(sum(
                weight * channel[u][a][state[fibres[u]]] * channel[v][b][state[fibres[v]]]
                * channel[w][c][state[fibres[w]]] * channel[z][d][state[fibres[z]]]
                for state, weight in weights.items() if weight
            ))
        matrix.append(row)
    return rank(matrix)


def check_quartets(k, fibres, weights, rng):
    channel = channels(k, len(fibres), rng)
    outputs = tuple(range(len(fibres)))
    maxima = {pair: 0 for pair in combinations(outputs, 2)}
    checks = 0
    for u, v, w, z in combinations(outputs, 4):
        for left, right in [((u, v), (w, z)), ((u, w), (v, z)), ((u, z), (v, w))]:
            flattened_rank = quartet_rank(k, fibres, weights, left + right, channel)
            for pair in (left, right):
                maxima[pair] = max(maxima[pair], flattened_rank)
            checks += 1
    for (u, v), maximum in maxima.items():
        if fibres[u] == fibres[v]:
            assert maximum <= k
        else:
            support = {(state[fibres[u]], state[fibres[v]])
                       for state, weight in weights.items() if weight}
            assert maximum == len(support)
            assert (maximum > k) == (len(support) > k)
    return checks


def main():
    rng = Random(2208)
    cut_cases = 0
    quartet_cases = 0
    for k, fibres in [(2, [0, 0, 1, 2, 1]), (2, [0, 1, 1, 2, 0, 2]),
                      (3, [0, 1, 0, 1])]:
        values = {word: rng.randrange(-4, 5) for word in words(k, max(fibres) + 1)}
        cut_cases += check_cuts(k, fibres, values)
    for k, fibres in [(2, [0, 0, 1, 1]), (2, [0, 0, 1, 2, 2, 1, 0]),
                      (3, [0, 1, 0, 1])]:
        assignments = words(k, max(fibres) + 1)
        for low, high in [(1, 4), (0, 2)]:
            weights = {word: rng.randrange(low, high + 1) for word in assignments}
            quartet_cases += check_quartets(k, fibres, weights, rng)
    three_support = {(0, 0): 1, (0, 1): 2, (1, 0): 1, (1, 1): 0}
    quartet_cases += check_quartets(2, [0, 1, 0, 1], three_support, rng)
    equal_states = {(0, 0): 1, (0, 1): 0, (1, 0): 0, (1, 1): 1}
    quartet_cases += check_quartets(2, [0, 1, 0, 1], equal_states, rng)
    print(f"{cut_cases} exact cut checks and {quartet_cases} exact quartet ranks passed.")


if __name__ == "__main__":
    main()
