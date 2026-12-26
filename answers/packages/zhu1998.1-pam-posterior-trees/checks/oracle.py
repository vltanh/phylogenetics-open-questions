"""Exact finite oracles for quartet compatibility and posterior support."""

from fractions import Fraction
from itertools import combinations_with_replacement, product

from trees import full_quartet, reduced_quartet


PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
SPLITS = ((0, 1), (0, 2), (0, 3))
NAMES = ("01|23", "02|13", "03|12", "star")


def distances(split, pendants, length):
    return tuple(pendants[i] + pendants[j] + length * ((i in split) != (j in split))
                 for i, j in PAIRS)


def topology(matrix):
    sums = (matrix[0] + matrix[5], matrix[1] + matrix[4], matrix[2] + matrix[3])
    return 3 if len(set(sums)) == 1 else sums.index(min(sums))


def check_demo():
    matrices = {}
    for split in SPLITS:
        for pendants in product(range(31), repeat=3):
            for split_distance in (20, 30):
                leaf = next(i for i in range(4) if i not in split)
                other = next(i for i in range(4) if i not in split and i != leaf)
                fixed = dict(zip((i for i in range(4) if i != other), pendants))
                fixed[other] = split_distance - fixed[leaf]
                if fixed[other] < 0:
                    continue
                for length in range(0, 11, 5):
                    matrix = distances(split, fixed, length)
                    if all(x in (20, 30) for x in matrix) and matrix[2] == matrix[3] == 30:
                        matrices[matrix] = topology(matrix)

    # These are all coherent support tuples, independently by their pendant
    # and internal lengths. The allowed distances give integral pendant
    # lengths, and the internal length is half of a difference of block sums.
    draws = []
    for atoms in combinations_with_replacement(matrices, 4):
        if tuple(sum(matrix[i] == 20 for matrix in atoms) for i in range(6)) == (1, 1, 0, 0, 1, 1):
            draws.append(tuple(Fraction(sum(matrices[x] == s for x in atoms), 4) for s in range(4)))
    assert draws
    expected = {name: [float(min(x[i] for x in draws)), float(max(x[i] for x in draws))]
                for i, name in enumerate(NAMES)}
    # For a resolved block, the event is a union of the low-distance events.
    # The lower and upper bounds are the largest marginal mass and their sum.
    # A star is the complement of the two disjoint resolved events.
    assert expected == dict(zip(NAMES, ([0.25, 0.5], [0.25, 0.5], [0, 0], [0, 0.5])))
    live = {20: Fraction(1, 4), 30: Fraction(3, 4)}
    atom = {30: Fraction(1)}
    supports = [live, live, atom, atom, live, live]
    assert full_quartet(supports) == reduced_quartet(supports) == expected


def check_unsupported_atom():
    rare = Fraction(1, 10**12)
    supports = [{2: 1 - rare, 3: rare}] + [{2: 1}] * 5
    # The row for distance 3 has no feasible quartet tuple. The conclusion
    # follows from the exact positive mass, even below the LP tolerance.
    assert full_quartet(supports) is None
    assert reduced_quartet(supports) is None


if __name__ == "__main__":
    check_demo()
    check_unsupported_atom()
    print("Independent edge-length enumeration and exact unsupported-atom rejection passed.")
