"""Check star inversion against the complete law of small labelled graphs."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from sympy import Matrix

from recover import decode


def complete_law(prior, edges_by_class, vertex_count):
    """Enumerate hidden assignments and named edge colours."""
    pairs = tuple(combinations(range(vertex_count), 2))
    alphabet = range(len(edges_by_class[0][0]))
    classes = range(len(prior))
    weights_and_rows = [
        (prod(prior[a] for a in assignment),
         tuple(edges_by_class[assignment[i]][assignment[j]] for i, j in pairs))
        for assignment in product(classes, repeat=vertex_count)
    ]
    table = {}
    for colours in product(alphabet, repeat=len(pairs)):
        table[colours] = sum(
            weight * prod(row[c] for row, c in zip(rows, colours, strict=True))
            for weight, rows in weights_and_rows
        )
    assert sum(table.values()) == 1
    return pairs, table


def observables(colours, pairs, table):
    """Accumulate star tables by projecting the full observed law."""
    first = [0] * colours
    gram = [[0] * colours for _ in range(colours)]
    extra = [[[0] * colours for _ in range(colours)] for _ in range(colours)]
    bridge = [[[0] * colours for _ in range(colours)] for _ in range(colours)]
    left, right, other, middle = [pairs.index(pair)
                                  for pair in ((0, 2), (1, 3), (0, 3), (0, 1))]
    for event, mass in table.items():
        i, j, k, t = (event[h] for h in (left, right, other, middle))
        first[i] += mass
        gram[i][k] += mass
        extra[t][i][k] += mass
        bridge[t][i][j] += mass
    return ([(c,) for c in range(colours)], Matrix(first), Matrix(gram),
            [Matrix(values) for values in extra], [Matrix(values) for values in bridge])


def check_joint_labels():
    prior = (Fraction(1, 3),) * 3
    diagonal = Fraction(2, 3)
    off_diagonal = Fraction(1, 6)
    # Three exchangeable colour coordinates, none separating all groups alone.
    rows = tuple(tuple(
        tuple(diagonal if c == a == b else
              off_diagonal if a == b else
              Fraction(5, 12) if c in (a, b) else off_diagonal
              for c in range(3))
        for b in range(3))
        for a in range(3))
    pairs, table = complete_law(prior, rows, 4)
    got_prior, got_edges = decode(*observables(3, pairs, table), classes=3)
    assert tuple(got_prior) == prior
    order = [tuple(got_edges[c][j, j] for c in range(3)).index(diagonal)
             for j in range(3)]
    assert sorted(order) == [0, 1, 2]
    assert all(got_edges[c][i, j] == rows[order[i]][order[j]][c]
               for i, j, c in product(range(3), repeat=3))

    # A vertex-group permutation does not change the complete law.
    reversed_rows = tuple(tuple(rows[2 - a][2 - b] for b in range(3))
                          for a in range(3))
    assert complete_law(prior, reversed_rows, 4)[1] == table

    # Two different latent classes cannot account for the observed Gram rank.
    assert observables(3, pairs, table)[2].det() > 0


def check_source_coarsening():
    prior = (Fraction(1, 4), Fraction(3, 4))
    rows = tuple(tuple(
        tuple(Fraction(n, 10) for n in entry)
        for entry in row)
        for row in (((6, 3, 1), (1, 5, 4)), ((1, 5, 4), (2, 1, 7))))
    pairs, coloured_law = complete_law(prior, rows, 4)
    binary_rows = tuple(tuple((row[0] + row[1], row[2]) for row in entries)
                        for entries in rows)
    _, binary_law = complete_law(prior, binary_rows, 4)
    projected = dict.fromkeys(binary_law, 0)
    for colours, mass in coloured_law.items():
        projected[tuple(int(c == 2) for c in colours)] += mass
    assert projected == binary_law
    # Recover the two-group model with unequal priors and nonadditive laws.
    got_prior, got_edges = decode(*observables(3, pairs, coloured_law), classes=2)
    order = [prior.index(weight) for weight in got_prior]
    assert sorted(order) == [0, 1]
    assert all(got_edges[c][i, j] == rows[order[i]][order[j]][c]
               for i, j, c in product(range(2), range(2), range(3)))


if __name__ == "__main__":
    check_joint_labels()
    check_source_coarsening()
    print("Complete-law inversion, Gram rank and coarsening checks passed.")
