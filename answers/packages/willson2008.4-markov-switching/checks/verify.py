"""Exhaustive general/synthetic checks of the structural reconstruction backend."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from solve import reconstruct


def subsets(values):
    values = tuple(values)
    for mask in range(1 << len(values)):
        yield {v for j, v in enumerate(values) if mask >> j & 1}


def adjacency(vertices, arcs):
    parents = {v: set() for v in vertices}
    children = {v: set() for v in vertices}
    for u, v in arcs:
        parents[v].add(u)
        children[u].add(v)
    return parents, children


def reachable(succ, start, permitted):
    queue, seen = [start], {start}
    while queue:
        for v in (succ[queue.pop()] & permitted) - seen:
            seen.add(v)
            queue.append(v)
    return seen


def ground_truth(vertices, arcs, samples, rho):
    parents, children = adjacency(vertices, arcs)
    heads = sorted(v for v in vertices if len(parents[v]) > 1)
    fixed = {arc for arc in arcs if arc[1] not in heads}
    switchings = list(product(*(sorted(parents[v]) for v in heads)))
    states, edge_certificates = [], set()
    for choices in switchings:
        edges = fixed | set(zip(choices, heads))
        p, c = adjacency(vertices, edges)
        for u, v in edges:
            if (u in samples or len(c[u]) > 1) and (v in samples or len(c[v]) > 1):
                edge_certificates.add((u, v))
        paths = {}
        for sample in samples:
            chain = {sample}
            v = sample
            while p[v]:
                v = next(iter(p[v]))
                chain.add(v)
            paths[sample] = chain
        states.append({(a, b): rho ** len(paths[a] ^ paths[b])
                       for a, b in combinations(sorted(samples), 2)})
    support = [(i, j) for i, j in combinations(range(len(switchings)), 2)
               if sum(a != b for a, b in zip(switchings[i], switchings[j])) == 1]
    assert edge_certificates == arcs
    assert len({tuple(s.items()) for s in states}) == len(states)
    return states, support


def check(vertices, arcs, samples, rng):
    rho = rng.choice([Fraction(1, 3), Fraction(2, 3), Fraction(5, 7)])
    states, support = ground_truth(vertices, arcs, samples, rho)
    order = list(range(len(states)))
    rng.shuffle(order)
    changed = {j: i for i, j in enumerate(order)}
    unit, recovered = reconstruct(0, samples, [states[j] for j in order],
                                  [(changed[i], changed[j]) for i, j in support])
    assert unit == (rho**2 if arcs else None)
    assert set(recovered.labels) == samples
    assert recovered.root == recovered.labels[0]
    reconstructed_vertices = {recovered.root} | {v for edge in recovered.arcs for v in edge}
    assert len(reconstructed_vertices) == len(vertices)
    hidden = sorted(reconstructed_vertices - set(recovered.labels.values()))
    observed_map = {v: a for a, v in recovered.labels.items()}
    for perm in permutations(vertices - samples):
        iso = {**observed_map, **dict(zip(hidden, perm))}
        if {(iso[u], iso[v]) for u, v in recovered.arcs} == arcs:
            return len(states)
    raise AssertionError("reconstructed network differs from the source")


def main():
    rng = Random(4052008)
    totals = Counter()
    for n in range(1, 7):
        vertices = set(range(n))
        for arcs in subsets(combinations(range(n), 2)):
            parents, children = adjacency(vertices, arcs)
            if any(not parents[v] for v in vertices - {0}):
                continue
            reach = {u: reachable(children, u, vertices) for u in vertices}
            if any(any(w != u and w in reach[u] for w in parents[v]) for u, v in arcs):
                continue
            base = {0} | {v for v in vertices if len(children[v]) <= 1}
            normal = {v for v in vertices if len(parents[v]) == 1}
            normal_reach = [reachable(children, u, normal) for u in vertices]
            for extra in subsets(vertices - base):
                sampled = base | extra
                if any(not reach_u & sampled for reach_u in normal_reach):
                    continue
                totals["sampled networks"] += 1
                totals["state trees"] += check(vertices, arcs, sampled, rng)
    for arcs, samples in [
        ({(0, 1), (0, 2), (1, 3), (2, 4), (1, 5), (2, 5), (5, 6), (5, 7)},
         {0, 3, 4, 6, 7}),
        ({(0, 1), (0, 2), (1, 3), (2, 4), (1, 5), (2, 5), (1, 6), (2, 6)},
         {0, 3, 4, 5, 6}),
        ({(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (1, 7), (2, 7), (3, 7)},
         {0, 4, 5, 6, 7}),
    ]:
        totals["larger named structures"] += 1
        totals["state trees"] += check({v for edge in arcs for v in edge}, arcs, samples, rng)
    print(dict(totals))


if __name__ == "__main__":
    main()
