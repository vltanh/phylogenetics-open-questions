"""Compare nested daughter completion with direct genealogy enumeration."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from verify import canonical_pair, count_transition, edge_probability, mask, target_clades


def finite_count(initial, remaining, u):
    if initial == 1:
        return Q(remaining == 1)
    if initial == 2:
        return {1: 1 - u, 2: u}[remaining]
    assert initial == 3
    return {1: 1 - 3 * u / 2 + u ** 3 / 2, 2: 3 * (u - u ** 3) / 2,
            3: u ** 3}[remaining]


def direct_segment(lineages, u):
    output = defaultdict(Q)

    def choose(state, remaining, mass):
        if len(state) == remaining:
            output[tuple(sorted(state, key=mask))] += mass
            return
        for i, j in combinations(range(len(state)), 2):
            merged = canonical_pair(state[i], state[j])
            chosen = tuple(v for k, v in enumerate(state) if k not in (i, j)) + (merged,)
            choose(chosen, remaining, mass / comb(len(state), 2))

    for remaining in range(1, len(lineages) + 1):
        weight = finite_count(len(lineages), remaining, u)
        if weight:
            choose(tuple(lineages), remaining, weight)
    assert sum(output.values()) == 1
    return output


def direct_two_stage(first, later, low, top):
    weights = defaultdict(Q)
    for entry, first_weight in direct_segment(first, low).items():
        for root, top_weight in direct_segment(entry + tuple(later), top).items():
            if len(root) == 1:
                weights[root[0]] += first_weight * top_weight
    return weights


def table_two_stage(topology, low, top):
    mates = target_clades(topology)
    first = edge_probability({(1, 2): Q(1)}, mates, low)
    then = {tuple(sorted(config + (4,))): p for config, p in first.items()}
    return edge_probability(then, mates, top).get((7,), Q(0))


def substitute(topology, labels):
    if isinstance(topology, int):
        return labels[topology]
    return canonical_pair(*(substitute(branch, labels) for branch in topology))


def check_nested_daughters():
    child = canonical_pair(0, 1)
    child_complete = direct_segment((0, 1), Q(1, 2))[(child,)]
    assert child_complete == Q(1, 2)
    low, top = Q(3, 4), Q(2, 3)
    normalized = defaultdict(Q)
    for parent, p in direct_two_stage((child, 2), (3,), low, top).items():
        for root, q in direct_two_stage((parent, 4), (5,), Q(1, 3), Q(0)).items():
            normalized[root] += p * q
    denominator = sum(normalized.values())
    assert denominator > 0
    contracted_parent = direct_two_stage((0, 1), (2,), low, top)
    contracted_mother = direct_two_stage((0, 1), (2,), Q(1, 3), Q(0))
    scalar = sum(count_transition(2, i, low) * count_transition(i + 1, 1, top)
                 for i in (1, 2))
    assert denominator == scalar
    calculated = defaultdict(Q)
    for parent in contracted_parent:
        expanded = substitute(parent, (child, 2, 3))
        for root in contracted_mother:
            full = substitute(root, (expanded, 4, 5))
            calculated[full] += table_two_stage(parent, low, top) / scalar * table_two_stage(
                root, Q(1, 3), Q(0))
    assert calculated == {topology: weight / denominator for topology, weight in normalized.items()}


if __name__ == "__main__":
    check_nested_daughters()
    print("Independent exact nested-daughter genealogies agree with the factored probability tables")
