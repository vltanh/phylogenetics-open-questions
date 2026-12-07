"""Independent exact checks on synthetic unrooted trees and a finite particle model."""

from fractions import Fraction
from itertools import product
from math import prod

from verify import column_intensities


STATES = '-ab'


def orient(edges, root):
    adjacency = {}
    for a, b, fidelity in edges:
        adjacency.setdefault(a, []).append((b, fidelity))
        adjacency.setdefault(b, []).append((a, fidelity))
    stack = [(root, None)]
    result = []
    while stack:
        parent, last = stack.pop()
        for child, edge in adjacency[parent]:
            if child != last:
                result.append((parent, child, edge))
                stack.append((child, parent))
    return result


def transition(a, b, fidelity):
    if a == '-':
        return Fraction(b == '-')
    if b == '-':
        return 1 - fidelity
    sign = 1 if a == b else -1
    return fidelity * (1 + sign * fidelity) / 2


def column_distribution(edges, leaves, root):
    oriented = orient(edges, root)
    nodes = tuple(sorted({root, *(u for u, _, _ in oriented), *(v for _, v, _ in oriented)}))
    entries = {}
    for insertion, entrance in [(root, Fraction(1)), *[(v, 1 - s) for _, v, s in oriented]]:
        descendants = {insertion}
        for u, v, _ in oriented:
            if u in descendants:
                descendants.add(v)
        for letters in product(STATES, repeat=len(nodes)):
            labels = dict(zip(nodes, letters, strict=True))
            if labels[insertion] == '-':
                continue
            # Nodes not descended from the insertion have the absorbing gap state.
            if any(labels[u] != '-' for u in nodes if u not in descendants):
                continue
            col = ''.join(labels[leaf] for leaf in leaves)
            if all(letter == '-' for letter in col):
                continue
            weight = entrance * prod(
                transition(labels[u], labels[v], s)
                for u, v, s in oriented if u in descendants
            ) / 2
            entries[col] = entries.get(col, Fraction(0)) + weight
    return entries


def check_tree_columns():
    old = ((0, 3, Fraction(1, 2)), (3, 1, Fraction(1, 3)), (3, 2, Fraction(1, 4)))
    new = ((0, 4, Fraction(3, 4)), (4, 3, Fraction(2, 3)), *old[1:], (4, 5, Fraction(2, 5)))
    old_leaves = (0, 1, 2)
    new_leaves = (0, 1, 2, 5)
    old_oracle = column_distribution(old, old_leaves, 0)
    new_oracle = column_distribution(new, new_leaves, 0)
    for root in (0, 1, 2, 3, 4, 5):
        assert column_distribution(new, new_leaves, root) == new_oracle
    assert old_oracle == column_intensities(old, old_leaves)
    assert new_oracle == column_intensities(new, new_leaves)
    assert all(sum(new_oracle[col + x] for x in STATES) == value for col, value in old_oracle.items())


def check_particle_expectation():
    """Enumerate the two-stage particle system with an exact resampling law."""
    initial_q = (Fraction(1, 3), Fraction(2, 3))
    first_weight = (Fraction(1, 5), Fraction(1, 2))
    subproposal = ((Fraction(3, 4), Fraction(1, 4)), (Fraction(1, 2), Fraction(1, 2)))
    child_mass = ((Fraction(1, 96), Fraction(3, 96)), (Fraction(6, 96), Fraction(8, 96)))
    estimate = [[Fraction(0), Fraction(0)] for _ in initial_q]
    ratio = Fraction(0)
    for first in product(range(2), repeat=2):
        prob = prod(initial_q[x] for x in first)
        z1 = sum(first_weight[x] for x in first) / 2
        states = [(j, c) for j in range(2) for c in range(2)]
        for pair in product(states, repeat=2):
            probability = prob * prod(
                first_weight[first[j]] / (2 * z1) * subproposal[first[j]][c] for j, c in pair
            )
            realized = []
            for j, c in pair:
                x = first[j]
                weight = child_mass[x][c] / (initial_q[x] * first_weight[x] * subproposal[x][c])
                estimate[x][c] += probability * z1 * weight / 2
                realized.append((x, c, weight))
            ratio += probability * sum(w for x, c, w in realized if (x, c) == (0, 0)) / sum(
                w for _, _, w in realized
            )
    assert tuple(map(tuple, estimate)) == child_mass
    assert ratio != child_mass[0][0] / sum(map(sum, child_mass))


if __name__ == '__main__':
    check_tree_columns()
    check_particle_expectation()
    print('Independent root moves, column restriction and finite resampling expectation agree.')
