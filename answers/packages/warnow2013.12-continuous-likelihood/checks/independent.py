"""Exact general-Markov examples for the quartet gap and likelihood envelope."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import ceil, prod


STATES = range(4)
PATTERNS = tuple(product(STATES, repeat=4))
PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def renewal(retention, mass):
    return tuple(tuple(retention * (i == j) + (1 - retention) * mass[j]
                       for j in STATES) for i in STATES)


def push(mass, transition):
    return tuple(sum(w * row[j] for w, row in zip(mass, transition)) for j in STATES)


def joint(selected, x, y):
    return tuple(tuple(sum(probability for pattern, probability in selected.items()
                           if pattern[x] == i and pattern[y] == j)
                       for j in STATES) for i in STATES)


def determinant(matrix):
    def signed_term(permutation):
        inversions = sum(i > j for i, j in combinations(permutation, 2))
        return (-1) ** inversions * prod(matrix[i][j] for i, j in enumerate(permutation))
    return sum(map(signed_term, permutations(range(len(matrix)))))


def quartet_law(placement, mass, internal, pendants):
    def value(pattern):
        return sum(mass[u] * internal[u][v] *
                   prod(pendants[i][u if i in placement else v][symbol]
                        for i, symbol in enumerate(pattern))
                   for u, v in product(STATES, repeat=2))
    return {pat: value(pat) for pat in PATTERNS}


def rounded(row, m):
    units = [ceil(m*p) for p in row]
    return tuple(Q(x,sum(units)) for x in units)


def total_variation(a,b):
    return sum(abs(a[x] - b[x]) for x in a) / 2


def quartet_gap_and_envelope():
    mass = (Q(1, 10), Q(2, 10), Q(3, 10), Q(4, 10))
    target = mass[::-1]
    central = renewal(Q(3,5), target)
    pendants = tuple(renewal(Q(k,9), target if k % 2 else mass) for k in (4,5,6,7))
    p = quartet_law((0,1), mass, central, pendants)
    assert sum(p.values()) == 1 and min(p.values()) > 0
    pair = {ij: joint(p,*ij) for ij in combinations(STATES,2)}
    mul = {ij: abs(determinant(table)) for ij,table in pair.items()}
    alpha = min(mul.values())
    assert alpha > 0
    products = [prod(mul[i] for i in pairing) for pairing in PAIRINGS]
    assert products[0] > products[1] == products[2]
    # The normalized internal determinant is at most 9/10, so the internal
    # negative logarithm is at least 1/10 by the tangent at one.
    opposite = push(mass, central)
    internal_joint = tuple(tuple(mass[i] * central[i][j] for j in STATES) for i in STATES)
    assert determinant(internal_joint)**2 <= Q(9,10)**2 * prod(mass) * prod(opposite)
    delta = alpha / 320
    alternatives = [quartet_law((0,2), mass, edge, pendants)
                    for edge in (central, renewal(Q(1), target), renewal(Q(0), target))]
    alternatives.append(quartet_law((0,2), (Q(0), *target[1:3], Q(1,2)), central, pendants))
    for candidate in alternatives:
        assert sum(candidate.values()) == 1 and min(candidate.values()) >= 0
        assert total_variation(p, candidate) > delta
        for ij, table in pair.items():
            rival = joint(candidate, *ij)
            difference = sum(abs(a-b) for row, other in zip(table, rival) for a,b in zip(row,other))
            assert abs(determinant(table) - determinant(rival)) <= difference
            assert difference <= 2 * total_variation(p, candidate)
    for m in (4, 9, 20):
        q = quartet_law((0,2), mass, central, pendants)
        q_rounded = quartet_law((0,2), rounded(mass,m), tuple(rounded(row,m) for row in central),
                                tuple(tuple(rounded(row,m) for row in matrix) for matrix in pendants))
        assert sum(q_rounded.values()) == 1
        assert all(q[x] <= (1 + Q(4,m))**6 * q_rounded[x] for x in q)
        assert total_variation(p, q_rounded) > delta


def finite_likelihood_check():
    p = (Q(9,25),Q(16,25))
    q = p[::-1]
    affinity = Q(24,25)
    delta = abs(p[0] - q[0])
    assert delta**2 == 1 - affinity**2
    for k in range(1,9):
        paths = tuple(product(range(2), repeat=k))
        pi = [prod(p[i] for i in path) for path in paths]
        qi = [prod(q[i] for i in path) for path in paths]
        assert sum(pi) == sum(qi) == 1
        assert sum(weight for weight, other in zip(pi,qi) if weight <= other) <= affinity**k


if __name__ == '__main__':
    quartet_gap_and_envelope()
    finite_likelihood_check()
    print('PASS: exact general-Markov quartet gap, singular candidates, row-envelope domination, and finite likelihood tests')
