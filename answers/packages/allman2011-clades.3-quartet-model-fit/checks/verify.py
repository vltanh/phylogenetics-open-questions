"""Independently check the quartet gene laws and the inference certificates."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from fit import BALANCED, CATERPILLAR, candidates, fit, law, lower_bound, residual


def ordered(nodes):
    return tuple(sorted(nodes, key=repr))


def next_forests(forest):
    for i, j in combinations(range(len(forest)), 2):
        tree = ordered((forest[i], forest[j]))
        yield ordered([node for k, node in enumerate(forest) if k not in (i, j)] + [tree])


def advance(forest, survival=None):
    """A finite species edge, or the infinite population above the root."""
    size = len(forest)
    if size == 1:
        return {forest: Q(1)}
    if survival is None:
        probabilities = [Q(0)] * (size - 1) + [Q(1)]
    elif size == 2:
        probabilities = [survival, 1 - survival]
    elif size == 3:
        probabilities = [
            survival**3,
            Q(3, 2) * (survival - survival**3),
            1 - Q(3, 2) * survival + survival**3 / 2,
        ]
    else:
        raise ValueError("a finite branch with four lineages is absent on a quartet")

    step = {forest: Q(1)}
    result = defaultdict(Q)
    for k, p in enumerate(probabilities):
        for state, weight in step.items():
            result[state] += p * weight
        if k + 1 < len(probabilities):
            following = defaultdict(Q)
            for state, weight in step.items():
                for child in next_forests(state):
                    following[child] += weight / comb(len(state), 2)
            step = following
    return {state: weight for state, weight in result.items() if weight}


def gene_law(topology, x, y):
    a, b, c, d = topology.labels
    result = defaultdict(Q)
    for ab, first in advance(ordered((a, b)), x).items():
        if topology.shape == "caterpillar":
            others = advance(ordered((*ab, c)), y)
            forests = ((ordered((*abc, d)), second) for abc, second in others.items())
        else:
            others = advance(ordered((c, d)), y)
            forests = ((ordered((*ab, *cd)), second) for cd, second in others.items())
        for forest, second in forests:
            for (tree,), third in advance(forest).items():
                result[tree] += first * second * third
    return result


def tree_clades(tree):
    if isinstance(tree, str):
        return frozenset((tree,)), set()
    left, a = tree_clades(tree[0])
    right, b = tree_clades(tree[1])
    leaves = left | right
    clades = a | b
    if 2 <= len(leaves) <= 3:
        clades.add(leaves)
    return leaves, clades


def msc_frequencies(topology, x, y):
    observed = defaultdict(Q)
    masses = gene_law(topology, x, y)
    assert sum(masses.values()) == 1
    for tree, mass in masses.items():
        for clade in tree_clades(tree)[1]:
            observed[clade] += mass
    return observed


def greedy(topology, values):
    chosen = []
    for clade in sorted(topology.coordinates, key=lambda c: (-values[c], tuple(sorted(c)))):
        if all(clade <= other or other <= clade or not clade & other for other in chosen):
            chosen.append(clade)
    return set(chosen)


def verify():
    taxa = ("A", "B", "C", "D")
    all_topologies = tuple(candidates(taxa))
    assert len({frozenset(tree_clades(t.tree)[1]) for t in all_topologies}) == 15
    grid = (Q(0), Q(1, 5), Q(47, 50), Q(97, 100), Q(1))
    for topology in all_topologies:
        for x in grid:
            for y in grid:
                actual = msc_frequencies(topology, x, y)
                values = tuple(actual[clade] for clade in topology.coordinates)
                assert values == law(topology.table, x, y)
                assert topology.inverse(values)[0] == (x, y)
                assert sum(values) == 2
                if 0 < x < 1 and 0 < y < 1:
                    output = fit(taxa, actual)
                    assert tree_clades(output["tree"])[1] == tree_clades(topology.tree)[1]
                    assert output["residual"] == "0"

    balance = next(t for t in all_topologies if t.shape == "balanced")
    low = law(BALANCED, Q(1, 4), Q(1, 4))
    high = law(BALANCED, Q(3, 4), Q(3, 4))
    average = tuple((a + b) / 2 for a, b in zip(low, high))
    assert balance.inverse(average)[0] == (Q(1, 2), Q(1, 2))
    assert average[1] == Q(5, 72) and law(BALANCED, Q(1, 2), Q(1, 2))[1] == Q(1, 18)
    outside = law(BALANCED, Q(11, 10), Q(1, 2))
    assert all(0 <= v <= 1 for v in outside)
    assert balance.inverse(outside)[0] == (Q(11, 10), Q(1, 2))
    assert min(gene_law(balance, Q(11, 10), Q(1, 2)).values()) == Q(1, 72)

    tolerance = Q(1, 4000)
    eps = Q(1, 200)
    xmin, xmax = Q(9, 10), Q(19, 20)
    ymin, ymax = Q(24, 25), Q(97, 100)
    delta = min(1 - xmax, (1 - ymax) * (1 - xmax * ymax * (1 + ymax) / 6)) / 2
    greedy_gap = ymin - 1 + xmin * ymin * (3 - 2 * ymax**2) / 18
    assert delta > 2 * eps + tolerance
    assert greedy_gap > Q(1, 80) > 2 * eps
    anomaly_checks = 0
    for topology in all_topologies:
        if topology.shape != "caterpillar":
            continue
        for x in (xmin, xmax):
            for y in (ymin, ymax):
                actual = msc_frequencies(topology, x, y)
                truth = tree_clades(topology.tree)[1]
                for sign in (-1, 1):
                    observed = {
                        clade: value + sign * eps * (-1)**i
                        for i, (clade, value) in enumerate(actual.items())
                    }
                    output = fit(taxa, observed)
                    assert tree_clades(output["tree"])[1] == truth
                    assert greedy(topology, observed) != truth
                    anomaly_checks += 1

    box = ((Q(1, 5), Q(3, 4)), (Q(2, 5), Q(4, 5)))
    arbitrary = tuple(Q(i, 11) for i in range(10))
    for table in (CATERPILLAR, BALANCED):
        bound = lower_bound(table, arbitrary, box)
        for x in (box[0][0], Q(1, 3), box[0][1]):
            for y in (box[1][0], Q(1, 2), box[1][1]):
                assert bound <= residual(arbitrary, law(table, x, y))
    print(f"Checked 375 exact MSC tables, all inverses, {anomaly_checks} perturbed cases, and both interval tables.")


if __name__ == "__main__":
    verify()
