"""Check row-set matching, exact root comparisons, and Walsh conditions."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product

from algebraic import count, isolated, matches, same_value
from collisions import at_candidate, bits, collision_systems, conditional_polynomials
from collisions import masked, row_matching, satisfied, walsh_matrix
from exceptions import evaluate, product as multiply
from networks import assignment_data, canonical, networks, unpack
from verify_profiles import binary_rows


@lru_cache(maxsize=256)
def direct_kernel(rates):
    """Form each transition by direct Bernoulli probabilities."""
    states = bits(len(rates))
    out = []
    for x in states:
        row = []
        for y in states:
            value = Q(1)
            for i, p in enumerate(rates):
                value *= p if x[i] != y[i] else 1-p
            row.append(value)
        out.append(row)
    return out


def check_equations(permutation, choices):
    matrix = walsh_matrix(permutation)
    d = len(permutation).bit_length()-1
    # Biases are signed powers of 1/2. Costs are integral in units of log(2).
    parameters = tuple(product(choices, repeat=d))
    specs = {x: tuple((1-sign*Q(1, 2**cost))/2 for sign, cost in x) for x in parameters}
    for x, y in product(parameters, repeat=2):
        p, q = specs[x], specs[y]
        A, B = direct_kernel(p), direct_kernel(q)
        direct = all(A[i][j] == B[u][v] for i, u in enumerate(permutation)
                     for j, v in enumerate(permutation))
        linear = all(
            sum(a*(sign < 0) for a, (sign, _) in zip(row, x+y, strict=True)) % 2 == 0 and
            sum(a*cost for a, (_, cost) in zip(row, x+y, strict=True)) == 0
            for row in matrix)
        assert direct == linear == satisfied(matrix, p, q), (permutation, x, y)


def check_roots():
    f = multiply((1, -6, 8), (1, -6, 8))
    assert count(tuple(map(Q, f)), Q(0), Q(1)) == 2
    roots = list(isolated(f))
    assert len(roots) == 2
    assert not same_value(roots[0], (0, 1), roots[1], (0, 1))
    x, = isolated((-1, 0, 2))
    y, = isolated((-1, 0, 0, 0, 2))
    assert same_value(x, (0, 1), y, (0, 0, 1))
    assert same_value(x, (2, -3, 5), y, (2, 0, -3, 0, 5))
    assert not same_value(x, (0, 1), y, (Q(1, 10**20), 0, 1))
    e, d = (4, 6, 6, 6, 6), (3, 5, 5, 5, 5)
    for left, right in [((5,), e), ((2,), (2,))]:
        F, G = {0: left, 1: d}, {0: right, 1: (4,)}
        (u, r, v, s), = matches(F, G)
        assert same_value(u, (0,)*r + (1,), v, (Q(1, 4),))
        assert same_value(v, (0,)*s + (1,), u, (Q(1, 4),))

    F = {0: (2,)*32, 1: (2,)*11 + (3,)*21}
    G = {0: (3,)*7 + (4,)*2, 1: (4,)*9}
    (x, r, y, s), = matches(F, G)
    assert same_value(x, (0,)*r + (1,), y, (Q(1, 3),))
    assert same_value(y, (0,)*s + (1,), x, (Q(1, 2),))


def check_rows():
    # An additional fresh bit disappears on averaging. The persistent labels reverse.
    def row(t):
        return ((Q(t),), (1-Q(t),))

    small = {(0,): row(Q(1, 4)), (1,): row(Q(3, 4))}
    large = {(0, 0): row(Q(5, 8)), (0, 1): row(Q(7, 8)),
             (1, 0): row(Q(1, 8)), (1, 1): row(Q(3, 8))}
    x, = isolated((-1, 2))
    perm = row_matching(x, masked(small, (0,)), x, masked(large, (0, 1)))
    assert perm == (1, 0)
    assert satisfied(walsh_matrix(perm), (0,), (0,))
    assert not satisfied(walsh_matrix(perm), (0,), (1,))

    # Independent enumerations of actual tree likelihoods, then a change of vertex names.
    for graph in networks(4):
        order = assignment_data(graph)[0]
        depth = unpack(graph)[-1]
        if len(order) == 2 and depth[order[0]] == depth[order[1]]:
            break
    else:
        raise AssertionError("No network with tied reticulation depths.")

    def rename(v):
        return v if v >= 0 else -1000-v

    other = frozenset((rename(a), rename(b)) for a, b in graph)
    assert canonical(graph) == canonical(other)
    rows = conditional_polynomials(graph, 2, 2)
    for z in (Q(1, 5), Q(3, 4)):
        direct = binary_rows(graph, z*z, order)
        for b, polynomials in rows.items():
            assert tuple(evaluate(f, z) for f in polynomials) == tuple(direct[b].values())

    x, = isolated((-1, 0, 2))
    y, = isolated((-1, 0, 0, 0, 2))
    systems = list(at_candidate(graph, other, 2, x, 1, y, 2))
    assert {a.left_fresh for a in systems} == set(bits(2))
    assert len(systems) == len(bits(2))
    for a in systems:
        assert a.right_fresh == a.left_fresh[::-1]
        frozen = tuple(Q(f, 2) for f in a.left_fresh)
        assert a.accepts(frozen, frozen[::-1])
        rates = tuple(Q(1, 2) if f else Q(i, 3) for i, f in enumerate(a.left_fresh))
        assert a.accepts(rates, rates[::-1])
        assert not a.accepts(rates, tuple(1 for _ in rates))
    assert any(a.permutation == (0, 2, 1, 3) for a in systems)
    for g, h in combinations(networks(3), 2):
        assert not list(collision_systems(g, h, 2))


def main():
    signs = tuple(product((1, -1), range(2)))
    for d in range(3):
        for e in permutations(range(2**d)):
            check_equations(e, signs)
    # A nonlinear bijection on a cube with repeated and signed eigenvalues.
    check_equations((0, 1, 2, 3, 4, 5, 7, 6), ((1, 0), (-1, 1), (1, 2)))
    check_roots()
    check_rows()
    print("PASS exact algebraic row comparisons, frozen realizations and Walsh rate systems")


if __name__ == "__main__":
    main()
