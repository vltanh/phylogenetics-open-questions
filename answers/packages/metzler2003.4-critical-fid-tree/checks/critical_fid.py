"""Reference critical FID bridge calculations with supplied exponential values."""

from fractions import Fraction
from math import lcm
from typing import NamedTuple

MATCH, DELETE, INSERT = range(3)
STEPS = ((1, 1), (1, 0), (0, 1))


def transitions(exposure, mean, survival):
    """Table 1. Pass survival = exp(-exposure) at the desired precision."""
    d = mean * (1 + exposure)
    persist = 1 - 1 / d
    entry = (1 - survival) / d
    return (
        (1 - (1 + exposure - survival) / d, exposure / d, entry),
        (survival / d, persist, entry),
        (
            exposure * survival / ((1 - survival) * d),
            (1 - survival * (1 + exposure)) / ((1 - survival) * d),
            persist,
        ),
    )


def forward(n, m, matrix, *, paired=True):
    table = [[[0, 0, 0] for _ in range(m + 1)] for _ in range(n + 1)]
    table[0][0][MATCH] = 1
    permitted = range(3) if paired else (DELETE, INSERT)
    for i in range(n + 1):
        for j in range(m + 1):
            for state in permitted:
                a, b = STEPS[state]
                if i + a <= n and j + b <= m:
                    table[i + a][j + b][state] = sum(
                        table[i][j][source] * matrix[source][state]
                        for source in range(3)
                    )
    return table


def weight_to_flank(table, matrix):
    return sum(table[-1][-1][source] * matrix[source][MATCH] for source in range(3))


def normalizer(n, m, matrix):
    return weight_to_flank(forward(n, m, matrix), matrix)


def matching_weight(n, m, matching, matrix):
    start_x, start_y = -1, -1
    answer = 1
    for i, j in matching + ((n, m),):
        gaps = forward(i - start_x - 1, j - start_y - 1, matrix, paired=False)
        answer *= weight_to_flank(gaps, matrix)
        start_x, start_y = i, j
    return answer


def matching_law(n, m, matching, matrix):
    return matching_weight(n, m, matching, matrix) / normalizer(n, m, matrix)


def draw_state(weights, rng):
    """Integer roulette for rational weights in a finite table."""
    exact_weights = tuple(Fraction(weight) for weight in weights)
    d = lcm(*(weight.denominator for weight in exact_weights))
    sizes = [int(weight * d) for weight in exact_weights]
    rank = rng.randrange(sum(sizes))
    for i, count in enumerate(sizes):
        if rank < count:
            return i
        rank -= count
    raise AssertionError("Weights must have positive total mass")


def draw_matching(n, m, matrix, rng):
    table = forward(n, m, matrix)
    i, j = n, m
    mode = MATCH
    result = []
    weights = tuple(table[i][j][s] * matrix[s][mode] for s in range(3))
    while i or j:
        mode = draw_state(weights, rng)
        delta_i, delta_j = STEPS[mode]
        i, j = i - delta_i, j - delta_j
        if mode == MATCH:
            result.append((i, j))
        weights = tuple(table[i][j][s] * matrix[s][mode] for s in range(3))
    return tuple(reversed(result))


def pruning_likelihood(lengths, matchings, equilibrium, substitution, observed):
    """Sum internal letters by pruning on the residue forest. Edge keys are ordered."""
    alphabet = range(len(equilibrium))
    neighbors = {(v, i): [] for v, n in lengths.items() for i in range(n)}
    for (u, v), matching in matchings.items():
        for i, j in matching:
            p = substitution[u, v]
            neighbors[u, i].append(((v, j), p))
            neighbors[v, j].append(((u, i), p))

    visited = set()

    def subtree(node, parent):
        visited.add(node)
        v, i = node
        evidence = [int(v not in observed or observed[v][i] == a) for a in alphabet]
        for child, matrix in neighbors[node]:
            if child != parent:
                partial = subtree(child, node)
                for a in alphabet:
                    evidence[a] *= sum(matrix[a][b] * partial[b] for b in alphabet)
        return evidence

    result = 1
    for node in neighbors:
        if node not in visited:
            vector = subtree(node, None)
            result *= sum(p * x for p, x in zip(equilibrium, vector))
    return result


class NNI(NamedTuple):
    u: int
    v: int
    a: int
    b: int


def edge(a, b):
    return tuple(sorted((a, b)))


def interchange(times, proposal):
    """Swap two off-edge attachments. Times travel along the moved arms."""
    u, v, a, b = proposal
    replacement = dict(times)
    t_a = replacement.pop(edge(u, a))
    t_b = replacement.pop(edge(v, b))
    replacement[edge(v, a)] = t_a
    replacement[edge(u, b)] = t_b
    return replacement, NNI(u, v, b, a)
