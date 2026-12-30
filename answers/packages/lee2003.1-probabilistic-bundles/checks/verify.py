"""Exact posterior checks for a graph-based mixture of aligned fragments."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
from random import Random


def graph_pass(edges, weight, keep):
    suffix = [Q(0)] * len(edges)
    suffix[-1] = Q(1)
    for v in range(len(edges) - 2, -1, -1):
        suffix[v] = weight[v] * sum(p * suffix[u] for u, p in edges[v] if keep(v, u))
    return suffix


def group_weights(edges, baseline, factors, alpha, keep):
    weights = [Q(0)] * (1 << len(factors))
    potentials = [Q(1)] * len(edges)
    mass = Q(1)
    previous = 0
    for step in range(1, len(weights)):
        mask = step ^ (step >> 1)
        changed = mask ^ previous
        i = changed.bit_length() - 1
        if mask & changed:
            mass *= baseline[i]
            for v, q in enumerate(factors[i]):
                potentials[v] *= q
        else:
            mass /= baseline[i]
            for v, q in enumerate(factors[i]):
                potentials[v] /= q
        weights[mask] = alpha * factorial(mask.bit_count() - 1) * mass * graph_pass(
            edges, potentials, keep
        )[0]
        previous = mask
    return weights


def partition_normalizers(weights):
    z = [Q(0)] * len(weights)
    z[0] = Q(1)
    for previous in range(1, len(weights)):
        pivot = previous & -previous
        rest = previous ^ pivot
        subset = rest
        while True:
            block = subset | pivot
            z[previous] += weights[block] * z[previous ^ block]
            if subset == 0:
                break
            subset = (subset - 1) & rest
    return z


def paths(edges, current=0, visited=(), mass=Q(1)):
    route = visited + (current,)
    if current == len(edges) - 1:
        yield route, mass
    for u, p in edges[current]:
        yield from paths(edges, u, route, mass * p)


def partitions(n):
    if n == 0:
        yield ()
    else:
        for previous in partitions(n - 1):
            member = 1 << (n - 1)
            yield previous + (member,)
            for i, block in enumerate(previous):
                yield previous[:i] + (block | member,) + previous[i + 1:]


def reference_block(mask, graph_paths, columns, masks, kernels, alpha, keep):
    likelihood = Q(0)
    for route, markov_mass in graph_paths:
        if not all(keep(v, u) for v, u in zip(route, route[1:])):
            continue
        template = {columns[v][0]: columns[v][1] for v in route[1:-1]}
        weight = markov_mass
        for i in range(len(masks)):
            if mask & (1 << i):
                for j in masks[i]:
                    weight *= kernels[i][j][template.get(j, 0)]
        likelihood += weight
    return alpha * factorial(mask.bit_count() - 1) * likelihood


def reference_partition(weights, n, pair=0):
    mass = Q(0)
    for partition in partitions(n):
        if pair and not any((block & pair) == pair for block in partition):
            continue
        weight = Q(1)
        for block in partition:
            weight *= weights[block]
        mass += weight
    return mass


def run():
    graphs = (
        (
            (((1, Q(1, 3)), (2, Q(2, 3))), ((3, Q(1, 2)), (4, Q(1, 2))),
             ((4, Q(1, 5)), (5, Q(4, 5))), ((4, Q(1, 2)), (6, Q(1, 2))),
             ((6, Q(1)),), ((6, Q(1)),), ()),
            (None, (0, 1), (0, 2), (1, 1), (2, 2), (2, 1), None),
        ),
        (
            (((1, Q(1, 4)), (2, Q(3, 4))), ((2, Q(1, 3)), (3, Q(2, 3))),
             ((3, Q(1, 5)), (4, Q(4, 5))), ((4, Q(1)),), ()),
            (None, (0, 2), (1, 1), (2, 2), None),
        ),
    )
    rng = Random(2411)
    blocks = normalizers = events = 0
    for edges, columns in graphs:
        candidates = tuple(paths(edges))
        assert sum(p for _, p in candidates) == 1
        queries = tuple((v, u) for v, row in enumerate(edges) for u, _ in row)
        for n in range(1, 7):
            for repeat in range(4):
                alpha = Q(repeat + 1, 2)
                masks = tuple(tuple(j for j in range(3) if rng.randrange(4)) for _ in range(n))
                kernels = tuple(tuple(tuple(Q(rng.randrange(1, 8), 8)
                                            for _ in range(3)) for _ in range(3)) for _ in range(n))
                baseline = []
                factors = []
                for i, mask in enumerate(masks):
                    term = Q(1)
                    for j in mask:
                        term *= kernels[i][j][0]
                    baseline.append(term)
                    factors.append(tuple(kernels[i][v[0]][v[1]] / kernels[i][v[0]][0]
                                         if v is not None and v[0] in mask else Q(1) for v in columns))
                full = (1 << n) - 1
                prior_mix = {}
                for missing in (None,) + queries:
                    def keep(v, u):
                        return (v, u) != missing
                    weights = group_weights(edges, baseline, factors, alpha, keep)
                    for mask in range(1, full + 1):
                        assert weights[mask] == reference_block(
                            mask, candidates, columns, masks, kernels, alpha, keep
                        )
                        blocks += 1
                    z = partition_normalizers(weights)
                    ref = reference_partition(weights, n)
                    assert z[full] == ref
                    normalizers += 1
                    if missing is None:
                        prior_mix["total"] = ref
                        for i, j in combinations(range(n), 2):
                            pair = (1 << i) | (1 << j)
                            numerator = sum(weights[mask] * z[full ^ mask]
                                            for mask in range(1, full + 1) if mask & pair == pair)
                            assert numerator == reference_partition(weights, n, pair)
                            events += 1
                    else:
                        probability = 1 - ref / prior_mix["total"]
                        assert 0 <= probability <= 1
                        events += 1
    print(f"{blocks} exact graph integrals; {normalizers} partition normalizers; {events} confidence events")


if __name__ == "__main__":
    run()
