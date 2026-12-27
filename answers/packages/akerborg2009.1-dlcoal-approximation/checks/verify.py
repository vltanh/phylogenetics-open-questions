"""Exact DLCoal one-lineage certificate and small-topology cross checks."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def count_transitions(start, z):
    """Distribution of exiting lineages for z = exp(-length in coalescent units)."""
    rate = {k: comb(k, 2) for k in range(1, start + 1)}
    coefficients = {start: Q(1)}
    out = {start: z**rate[start]}
    for end in range(start - 1, 0, -1):
        row = Counter()
        for j, value in coefficients.items():
            contribution = rate[end + 1] * value / (rate[j] - rate[end])
            row[end] += contribution
            row[j] -= contribution
        coefficients = row
        out[end] = sum(value * z**rate[j] for j, value in row.items())
    return out


def convolve_counts(left, right):
    table = Counter()
    for a, b in product(left, right):
        table[a + b] += left[a] * right[b]
    return table


def daughter_probability(tree, times, daughters):
    """Unnormalized count recursion; keys index edges by their child vertices."""
    def descend(node):
        if isinstance(node, int):
            return {1: Q(1)}
        left, right = node
        entry = convolve_counts(descend(left), descend(right))
        output = Counter()
        for k, weight in entry.items():
            for j, probability in count_transitions(k, times[node]).items():
                if j == 1 or node not in daughters:
                    output[j] += weight * probability
        return output

    left, right = tree
    return sum(convolve_counts(descend(left), descend(right)).values())


def canonical_pair(a, b):
    return tuple(sorted((a, b), key=repr))


def canonical_forest(trees):
    return tuple(sorted(trees, key=repr))


def next_merger(lineages):
    for i, j in combinations(range(len(lineages)), 2):
        yield canonical_forest(
            [t for k, t in enumerate(lineages) if k != i and k != j]
            + [canonical_pair(lineages[i], lineages[j])]
        )


def merges_to(lineages, goal):
    law = {lineages: Q(1)}
    for current in range(len(lineages), goal, -1):
        after = Counter()
        for forest, mass in law.items():
            for result in next_merger(forest):
                after[result] += mass / comb(current, 2)
        law = after
    return law


def enumerate_gene_law(tree, times, daughters):
    """Small-tree enumeration keeps labelled histories instead of just counts."""
    def descend(node):
        if isinstance(node, int):
            return {(node,): Q(1)}
        return send(node, False)

    def send(node, root):
        left, right = node
        first, second = descend(left), descend(right)
        law = Counter()
        for a, b in product(first, second):
            entry = canonical_forest(a + b)
            end_counts = {1: Q(1)} if root else count_transitions(len(entry), times[node])
            for k, mass in end_counts.items():
                if node in daughters and k != 1:
                    continue
                for forest, probability in merges_to(entry, k).items():
                    law[forest] += first[a] * second[b] * mass * probability
        return law

    return send(tree, True)


def nodes_below_root(node):
    if isinstance(node, int):
        return
    for child in node:
        if isinstance(child, tuple):
            yield child
            yield from nodes_below_root(child)


def canonical_tree(tree):
    if isinstance(tree, int):
        return tree
    return canonical_pair(*(canonical_tree(child) for child in tree))


def check_transitions():
    count = 0
    for k in range(1, 10):
        for z in (Q(0), Q(1, 5), Q(2, 3), Q(1)):
            law = count_transitions(k, z)
            assert sum(law.values()) == 1
            assert all(mass >= 0 for mass in law.values())
            assert law[k] == z**comb(k, 2)
            if k == 2:
                assert law[1] == 1 - z
            count += 1
    return count


def check_laws():
    total = 0
    fixtures = (
        ((0, 1), 2),
        ((0, 1), (2, 3)),
        (((0, 1), 2), (3, 4)),
        ((((0, 1), 2), 3), 4),
    )
    for tree in fixtures:
        nodes = list(nodes_below_root(tree))
        for values in product((Q(1, 3), Q(4, 5)), repeat=len(nodes)):
            times = dict(zip(nodes, values))
            complete = prod(1 - z for z in times.values())
            for flags in product((False, True), repeat=len(nodes)):
                daughters = {t for t, flag in zip(nodes, flags) if flag}
                law = enumerate_gene_law(tree, times, daughters)
                denominator = daughter_probability(tree, times, daughters)
                assert sum(law.values()) == denominator > 0
                same = law.get((canonical_tree(tree),), 0) / denominator
                assert 0 <= 1 - same <= 1 - complete / denominator <= 1 - complete
                constrained_all = daughter_probability(tree, times, set(nodes))
                assert constrained_all == complete
                total += 1
    return total


def check_three_labels():
    copies = ((0, 1), 2)
    for k in range(1, 30):
        z = Q(k, 30)
        times = {(0, 1): z}
        law = enumerate_gene_law(copies, times, set())
        mismatch = 1 - law[(canonical_tree(copies),)]
        assert mismatch == Q(2, 3) * z
    return 29


if __name__ == "__main__":
    print(f"Checked {check_transitions()} exact count kernels, "
          f"{check_laws()} bounded locus cases and "
          f"{check_three_labels()} short-mother topology lower bounds.")
