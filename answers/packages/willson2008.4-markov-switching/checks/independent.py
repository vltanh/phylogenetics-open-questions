"""Exact spin and update-event enumeration for the Markov model."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from json import dumps
from math import prod

from solve import reconstruct


def state_laws(vertices, arcs, labels, rho, epsilon):
    heads = {v: tuple(sorted(a for a, b in arcs if b == v)) for v in vertices[1:]}
    hybrids = tuple(v for v in heads if len(heads[v]) > 1)
    choices = tuple(product(*(heads[v] for v in hybrids)))
    emissions = []
    for chose in choices:
        selected = dict(zip(hybrids, chose, strict=True))
        parents = {v: selected.get(v, heads[v][0]) for v in vertices[1:]}
        law = defaultdict(F)
        for spins in product((-1, 1), repeat=len(vertices)):
            signs = dict(zip(vertices, spins, strict=True))
            mass = F(1, 2) * prod(
                (1 + rho * signs[v] * signs[parents[v]]) / 2 for v in vertices[1:]
            )
            law[tuple(signs[v] for v in labels.values())] += mass
        assert sum(law.values()) == 1
        emissions.append(law)

    index = {choice: i for i, choice in enumerate(choices)}
    transitions = []
    for choice in choices:
        row = [F(0) for _ in choices]
        i = index[choice]
        row[i] = 1 - epsilon if hybrids else 1
        for k, v in enumerate(hybrids):
            for parent in heads[v]:
                changed = choice[:k] + (parent,) + choice[k + 1:]
                row[index[changed]] += epsilon / (len(hybrids) * len(heads[v]))
        assert sum(row) == 1
        transitions.append(row)
    return emissions, transitions


def positive_pivots(transition):
    residual = [row[:] for row in transition]
    for i, row in enumerate(residual):
        pivot = row[i]
        assert pivot > 0
        for j in range(i + 1, len(residual)):
            factor = residual[j][i] / pivot
            residual[j] = [a - factor * b for a, b in zip(residual[j], row, strict=True)]


def check(vertices, arcs, labels, rho, epsilon):
    emissions, transition = state_laws(vertices, arcs, labels, rho, epsilon)
    sized = len(emissions)
    assert all(transition[i][j] == transition[j][i] for i, j in product(range(sized), repeat=2))
    positive_pivots(transition)
    assert len({tuple(law.items()) for law in emissions}) == sized

    if sized > 1:
        pattern = next(y for y in emissions[0] if len({law[y] for law in emissions}) > 1)
        masses = [law[pattern] for law in emissions]
        one = sum(masses) / sized
        two = sum(masses[i] * transition[i][j] * masses[j]
                  for i, j in product(range(sized), repeat=2)) / sized
        assert two > one**2

    names = tuple(labels)
    correlations = [
        {tuple(sorted((names[i], names[j]))): sum(y[i] * y[j] * mass for y, mass in law.items())
         for i, j in combinations(range(len(names)), 2)} for law in reversed(emissions)
    ]
    support = [(sized - i - 1, sized - j - 1) for i, j in product(range(sized), repeat=2)
               if transition[i][j] > 0]
    root = next(name for name, v in labels.items() if v == vertices[0])
    unit, result = reconstruct(root, names, correlations, support)
    assert unit == (rho**2 if arcs else None)
    assert result.root == result.labels[root]
    recovered_vertices = {result.root} | {v for edge in result.arcs for v in edge}
    assert len(recovered_vertices) == len(vertices)
    left = sorted(recovered_vertices - set(result.labels.values()))
    right = set(vertices) - set(labels.values())
    named = {result.labels[name]: labels[name] for name in labels}
    assert any(
        {(perm[a], perm[b]) for a, b in result.arcs} == arcs
        for hidden in permutations(right) if (perm := named | dict(zip(left, hidden, strict=True)))
    )
    return sized


def main():
    examples = {
        "singleton": ((0,), set(), {"r": 0}),
        "internal_sample": ((0, 1, 2), {(0, 1), (1, 2)}, {"m": 1, "r": 0, "z": 2}),
        "three_parents": (
            tuple(range(8)),
            {(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (1, 7), (2, 7), (3, 7)},
            {"v": 7, "r": 0, "c": 6, "b": 5, "a": 4},
        ),
        "nested_switches": (
            tuple(range(10)),
            {(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (1, 7), (2, 7),
             (7, 8), (7, 9), (3, 9)},
            {"r": 0, "a": 4, "b": 5, "c": 6, "s": 8, "t": 9},
        ),
    }
    sizes = {name: check(*fixture, F(7, 9), F(2, 3)) for name, fixture in examples.items()}
    try:
        reconstruct("r", ["r", "x"], [{("r", "x"): F(0)}], [])
    except ValueError:
        sizes["zero_correlation_rejected"] = True
    else:
        raise AssertionError("zero correlation accepted")
    print(dumps(sizes, indent=2))


if __name__ == "__main__":
    main()
