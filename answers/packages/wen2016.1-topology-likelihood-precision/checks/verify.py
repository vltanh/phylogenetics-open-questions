"""Exact finite network tests for the switch coupling and numerical gap.

Write x = exp(-length). At rational x the Kingman count kernel is rational.
The exact recursion enumerates all distributions over labelled lineages.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def add_mass(out, outcome, weight):
    if weight:
        out[outcome] += weight


def pair(a, b):
    return tuple(sorted((a, b), key=repr))


def forest(trees):
    return tuple(sorted(trees, key=repr))


def one_merge(parts):
    pairs = list(combinations(range(len(parts)), 2))
    result = Counter()
    for i, j in pairs:
        merger = pair(parts[i], parts[j])
        other = [tree for index, tree in enumerate(parts) if index not in (i, j)]
        result[forest([merger, *other])] += Fraction(1, len(pairs))
    return result


def count_kernel(start, end, decay):
    if start == 0:
        return Fraction(int(end == 0))
    if end == 0:
        return Fraction(0)
    rates = [comb(k, 2) for k in range(end, start + 1)]
    leading_rate = prod(rates[1:])
    return leading_rate * sum(
        decay ** rate / prod(other - rate for other in rates if other != rate)
        for rate in rates
    )


def edge_kernel(arriving, decay):
    """When decay is None, merge in the unbounded root population."""
    start = len(arriving)
    if start == 0:
        return Counter({(): Fraction(1)})
    levels = Counter({arriving: Fraction(1)})
    outcomes = Counter()
    for end in range(start, 0, -1):
        if decay is None:
            size_mass = Fraction(int(end == min(start, 1)))
        else:
            size_mass = count_kernel(start, end, decay)
        assert 0 <= size_mass <= 1
        for outcome, weight in levels.items():
            add_mass(outcomes, outcome, weight * size_mass)
        if end >= 2:
            lower = Counter()
            for state, state_mass in levels.items():
                for new, choice_mass in one_merge(state).items():
                    add_mass(lower, new, state_mass * choice_mass)
            levels = lower
    assert sum(outcomes.values()) == 1
    return outcomes


def exact_ms_network(parents, tips, edge_decay):
    states = Counter({((),) * len(parents): Fraction(1)})
    root = len(parents) - 1
    for node, adults in enumerate(parents[:-1]):
        update = Counter()
        for pending, prior in states.items():
            arriving = forest((*pending[node], *((tips[node],) if node in tips else ())))
            for choices in product(adults, repeat=len(arriving)):
                assignment_mass = Fraction(1, len(adults) ** len(arriving))
                assigned = [forest(tree for tree, choice in zip(arriving, choices)
                                   if choice == adult) for adult in adults]
                kernels = [edge_kernel(part, edge_decay[node, adult])
                           for adult, part in zip(adults, assigned)]
                for routed in product(*(kernel.items() for kernel in kernels)):
                    new = list(pending)
                    new[node] = ()
                    for adult, (trees, _) in zip(adults, routed):
                        new[adult] = forest((*new[adult], *trees))
                    add_mass(update, tuple(new), prior * assignment_mass *
                             prod(mass for _, mass in routed))
        states = update
    result = Counter()
    for pending, prior in states.items():
        for terminal, likelihood in edge_kernel(pending[root], None).items():
            final, = terminal
            add_mass(result, final, prior * likelihood)
    assert sum(result.values()) == 1
    return result


def switch_distribution(parents, tips):
    retics = [node for node, adults in enumerate(parents) if len(adults) == 2]
    result = Counter()
    for settings in product((0, 1), repeat=len(retics)):
        choice = dict(zip(retics, settings))
        descendants = [[] for _ in parents]
        for node, adults in enumerate(parents):
            if node in tips:
                descendants[node].append(tips[node])
            if not descendants[node]:
                continue
            assert len(descendants[node]) <= 2
            lineage = pair(*descendants[node]) if len(descendants[node]) == 2 \
                else descendants[node][0]
            if adults:
                descendants[adults[choice.get(node, 0)]].append(lineage)
            else:
                result[lineage] += Fraction(1, 2 ** len(retics))
    assert sum(result.values()) == 1
    return result


def main():
    examples = [
        (((3,), (4,), (6,), (4, 5), (5,), (6,), ()), dict(enumerate("ABC"))),
        (((3,), (4,), (5,), (4, 5), (6,), (6,), ()), dict(enumerate("ABC"))),
        (((4,), (5,), (6,), (9,), (5, 6), (7,), (8,), (8, 9), (10,), (10,), ()),
         dict(enumerate("ABCD"))),
    ]
    compared = 0
    for parents, tips in examples:
        edges = [(v, p) for v, adults in enumerate(parents) for p in adults]
        r = sum(len(adults) == 2 for adults in parents)
        margin = Fraction(1, 2 ** r)
        length = r + len(edges) + 3
        ages = [0 if v in tips else (v + 1) * length for v in range(len(parents))]
        assert all(ages[p] - ages[v] >= length for v, p in edges)
        switched = switch_distribution(parents, tips)
        for decays in [
            dict.fromkeys(edges, Fraction(1, 2)),
            dict.fromkeys(edges, Fraction(1, 16)),
            {(v, p): Fraction(1, 2) ** (ages[p] - ages[v]) for v, p in edges},
        ]:
            ms = exact_ms_network(parents, tips, decays)
            all_trees = set(ms) | set(switched)
            tv = sum(abs(ms[g] - switched[g]) for g in all_trees) / 2
            bound = 1 - prod(1 - x for x in decays.values())
            assert tv <= bound <= sum(decays.values())
            for g in all_trees:
                assert abs(ms[g] - switched[g]) <= tv
                compared += 1
            if bound <= margin / 8:
                for g in all_trees:
                    if switched[g] > 0:
                        assert 3 * ms[g] / 4 > margin / 2
                        assert ms[g] - margin / 8 > margin / 2
                    else:
                        assert 5 * ms[g] / 4 < margin / 2
                        assert ms[g] + margin / 8 < margin / 2
                    scaled = ms[g] / margin
                    assert round(scaled) == switched[g] / margin
    print(f"{compared} exact topology mass comparisons across 9 network/length settings")
    print("Variation bound, relative and absolute gaps, and switching-count rounding passed")


if __name__ == "__main__":
    main()
