#!/usr/bin/env python3
"""Independent small-instance audit of the SAT-to-parsimony construction.

The verifier builds the literal tree as an adjacency list and enumerates every
internal-state assignment. It never invokes Fitch's recurrence. The uniform
proof is in Lean; this script only checks the implementation and conventions.

Run: python3 checks/ancestral_audit.py
"""

from itertools import product


def cherry(variable, side):
    return (('taxon', variable, side, 0), ('taxon', variable, side, 1))


def tree(variable_count, modes):
    subtree = ('right',)
    for variable in reversed(range(variable_count)):
        first, second = cherry(variable, 0), cherry(variable, 1)
        subtree = (
            (first, (second, subtree)),
            (second, (first, subtree)),
            ((first, second), subtree),
        )[modes[variable]]
    return (('left',), subtree)


def leaf_state(leaf, clause):
    if leaf[0] == 'left':
        return 0
    if leaf[0] == 'right':
        return 1
    _, variable, side, copy = leaf
    polarity = clause[variable]
    if polarity == 0:  # absent variable: both cherries contain 0 and 1
        return copy
    return side if polarity == 1 else 1 - side


def minimum_edge_changes(topology, clause):
    edges, fixed, internal = [], {}, []

    def build(subtree):
        vertex = len(fixed) + len(internal)
        if isinstance(subtree[0], str):
            fixed[vertex] = leaf_state(subtree, clause)
        else:
            internal.append(vertex)
            for child in subtree:
                edges.append((vertex, build(child)))
        return vertex

    build(topology)
    return min(
        sum(assignment[u] != assignment[v] for u, v in edges)
        for values in product(range(2), repeat=len(internal))
        for assignment in [fixed | dict(zip(internal, values))]
    )


def main():
    checked = 0
    for variable_count in range(3):
        for modes in product(range(3), repeat=variable_count):
            topology = tree(variable_count, modes)
            for clause in product(range(3), repeat=variable_count):
                baseline = sum(2 if polarity == 0 else 1 for polarity in clause)
                satisfied = any(
                    (mode == 0 and polarity == 1)
                    or (mode == 1 and polarity == 2)
                    for mode, polarity in zip(modes, clause)
                )
                actual = minimum_edge_changes(topology, clause)
                expected = baseline + int(not satisfied)
                assert actual == expected, (
                    variable_count, modes, clause, actual, expected
                )
                checked += 1
    print(
        f'PASS: {checked} tree/character pairs; all ancestral assignments; '
        '0, 1, or 2 variables (up to 10 taxa).'
    )


if __name__ == '__main__':
    main()
