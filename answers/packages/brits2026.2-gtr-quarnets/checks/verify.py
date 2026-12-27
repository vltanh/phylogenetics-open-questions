"""Check exact GTR and equal-input quarnet distributions via ordinary-state pruning."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from gtr_quarnets import (  # noqa: E402
    SPLITS, basis_norms, canonical, decode, edge_witness, moment, pair_moments,
    pair_products, partition_masses, shape_and_split, star_scores, transform, triples,
)

PI = tuple(Q(j, 10) for j in (1, 2, 3, 4))
PHI = ((1, 1, 1, 1), (2, -1, 0, 0), (1, 1, -1, 0), (2, 2, 2, -3))


def transition(diagonal, pi=PI, basis=PHI):
    norms = basis_norms(pi, basis)
    return tuple(tuple(pi[y] * sum(
        a * v[x] * v[y] / n for a, v, n in zip(diagonal, basis, norms))
        for y in range(len(pi))) for x in range(len(pi)))


def switched_tree(edges, cycle_choices):
    for choices in product((0, 1), repeat=len(cycle_choices)):
        removed = {cycle[choice] for cycle, choice in zip(cycle_choices, choices)}
        yield {e: channel for e, channel in edges.items() if e not in removed}


def tree_distribution(edges, leaves, pi=PI):
    """Generate ordinary-state probabilities with direct pruning."""
    root = next(a for pair in edges for a in pair if a not in leaves)
    adjacency = {}
    for a, b in edges:
        adjacency.setdefault(a, []).append(b)
        adjacency.setdefault(b, []).append(a)
    visit = [(root, None)]
    for v, parent in visit:
        visit.extend((w, v) for w in adjacency[v] if w != parent)
    assert len(visit) == len(adjacency)
    for pattern in product(range(len(pi)), repeat=len(leaves)):
        labels = dict(zip(leaves, pattern))
        factors = {}
        for v, parent in reversed(visit):
            values = [Q(x == labels[v]) if v in labels else Q(1) for x in range(len(pi))]
            for msg in factors.get(v, ()):
                values = [a * b for a, b in zip(values, msg)]
            if parent is None:
                yield sum(a * b for a, b in zip(pi, values))
            else:
                kernel = edges[tuple(sorted((v, parent)))]
                msg = [sum(a * b for a, b in zip(row, values)) for row in kernel]
                factors.setdefault(parent, []).append(msg)


def distribution(edges, cycle_choices, kernel, leaves, pi=PI, weights=None):
    matrices = {e:kernel(x) for e,x in edges.items()}
    assert all(sum(row) == 1 and min(row) > 0 for M in matrices.values() for row in M)
    candidates = [tree_distribution(tree, leaves, pi)
                  for tree in switched_tree(matrices, cycle_choices)]
    if weights is None:
        weights = (Q(1, len(candidates)),) * len(candidates)
    assert min(weights) > 0 and sum(weights) == 1
    data = {pattern:sum(p*w for p,w in zip(probs, weights, strict=True))
            for pattern, probs in zip(product(range(len(pi)), repeat=len(leaves)),
                                      zip(*candidates, strict=True), strict=True)}
    assert sum(data.values()) == 1
    return data


def gtr(s):
    return transition((Q(1), s**10, s**11, s**12))


def f81(s):
    return transition((Q(1), s, s, s))


def relabel(table, order):
    return {tuple(pattern[i] for i in order):prob for pattern, prob in table.items()}


def permute_expected(kind, value, order):
    if kind == "four cycle":
        return (order.index(value[0]), order.index(value[1]))
    return canonical(*(order.index(i) for side in value for i in side))


def model_checks():
    assert all(sum(p*a*b for p,a,b in zip(PI, first, second)) == 0
               for i,first in enumerate(PHI) for second in PHI[i+1:])
    generator = transition((Q(0), Q(-10), Q(-11), Q(-12)))
    assert all(sum(row) == 0 and all(row[j] > 0 for j in range(4) if i != j)
               for i,row in enumerate(generator))
    assert all(PI[i]*generator[i][j] == PI[j]*generator[j][i]
               for i,j in product(range(4), repeat=2))


def ordinary_checks():
    b = Q(4, 5)
    w = Q(7, 8)
    tree = ({(0,4):b,(1,4):w,(4,5):w,(2,5):b,(3,5):w}, (), ("tree", ((0,1),(2,3))))
    quad = ({(0,4):b,(1,5):w,(2,6):b,(3,7):w,(4,5):b,(5,6):w,(4,7):w,(6,7):b},
            (((4,7),(6,7)),), ("four cycle", (3,1)))
    triangle = ({(0,4):b,(1,5):w,(4,5):b,(4,6):w,(5,6):b,(6,7):w,(2,7):w,(3,7):b},
                (((4,6),(5,6)),), ("single triangle", ((0,1),(2,3))))
    double = ({(0,4):b,(1,5):w,(2,8):w,(3,9):b,(4,5):b,(4,6):w,(5,6):b,
               (6,7):w,(7,8):w,(7,9):b,(8,9):w},
              (((4,6),(5,6)),((7,9),(8,9))), ("double triangle", ((0,1),(2,3))))
    pattern_count = 0
    for edges, choices, (kind, value) in (tree, quad, triangle, double):
        table = distribution(edges, choices, gtr, (0,1,2,3))
        for order in permutations(range(4)):
            assert shape_and_split(relabel(table, order), PI, PHI) == (
                kind, permute_expected(kind, value, order))
        pattern_count += len(table)
    # Uniform Hadamard modes have constant squared functions. This exercises
    # the distinct-mode portion of the trinet theorem through actual tables.
    uniform = (Q(1,4),)*4
    hadamard = ((1,1,1,1), (1,-1,1,-1), (1,1,-1,-1), (1,-1,-1,1))
    def symmetric(s):
        return transition((Q(1), s**10, s**11, s**12), uniform, hadamard)
    edges, choices, expected = quad
    table = distribution(edges, choices, symmetric, (0,1,2,3), uniform)
    for order in permutations(range(4)):
        kind, value = expected
        assert shape_and_split(relabel(table, order), uniform, hadamard) == (
            kind, permute_expected(kind, value, order))
    return pattern_count + len(table)


def pair_exception_check():
    half = Q(1,2)
    edges = {(0,4):half,(1,5):half,(2,8):half,(3,9):half,
             (4,5):Q(1,16),(4,6):half,(5,6):half,(6,7):Q(512,527),
             (7,8):Q(31,32)**2,(7,9):half,(8,9):half}
    choices = (((4,6),(5,6)),((7,9),(8,9)))
    table = distribution(edges, choices, f81, (0,1,2,3))
    T = transform(table, PHI)
    assert all(len(set(pair_products(T, i))) == 1 for i in (1, 2, 3))
    assert shape_and_split(table, PI, PHI) == ("double triangle", ((0,1),(2,3)))
    assert shape_and_split(table, PI, PHI, equal_input=True) == (
        "double triangle", ((0,1),(2,3)))
    masses = partition_masses(table, PI)
    assert len(masses) == 15 and sum(masses.values()) == 1 and min(masses.values()) == 0
    assert masses[0,0,1,1] > 0 and masses[0,1,0,1] == masses[0,1,1,0] == 0
    return len(table)


def algebra_checks():
    count = 0
    for f, A, B in product((Q(1,3),Q(1,2),Q(2,3)), repeat=3):
        m, n = A+B*f, A*f+B
        assert m*n/f - (A+B)**2 == A*B*(f+1/f-2) > 0
        for g, h in product((Q(1,3),Q(1,2),Q(2,3)), repeat=2):
            if f <= min(g,h):
                assert f+1/f > g/h+h/g
                count += 1
    return count



UNIFORM = (Q(1,4),)*4
HADAMARD = ((1,1,1,1), (1,-1,1,-1), (1,1,-1,-1), (1,-1,-1,1))


def theta_check():
    """Compute the full GTR collision by independent pruning of explicit graphs."""
    x, y, z = Q(4,7), Q(7,9), Q(5,11)
    u, t, b, v = Q(1,7), Q(7,10), Q(1,4), Q(4,25)
    theta = {(0,3):x, (1,6):y, (2,7):z, (3,4):u, (3,5):u,
             (4,6):t, (5,6):t, (4,7):t, (5,7):t}
    trinet = {(0,3):x, (1,4):y, (2,5):z, (3,4):v, (3,5):v, (4,5):b}
    assert len(theta) - len(set(sum(theta, ()))) + 1 == 2
    assert len(trinet) - len(set(sum(trinet, ()))) + 1 == 1
    for pi in (PI, UNIFORM, (Q(1,7), Q(2,7), Q(4,7))):
        def gen(s):
            return tuple(tuple(s * (i == j) + (1-s)*p for j,p in enumerate(pi))
                         for i in range(len(pi)))
        lhs = distribution(theta, (((4,6),(5,6)),((4,7),(5,7))), gen, (0,1,2), pi)
        rhs = distribution(trinet, (((3,4),(3,5)),), gen, (0,1,2), pi)
        assert lhs == rhs
        assert min(lhs.values()) > 0


def tied_parameters():
    """Common generator with positive, unequal rates. Solve for parental odds in each mode."""
    f, a, t, k = Q(1,4), Q(3,4), Q(3,4), Q(31,32)
    def odds(h):
        hybrid = a**h * (1+f**h) / (2 * Q(1,2)**h)
        port = 1 / (k**h * hybrid)
        assert t**h < port < 1
        return (port**2 - t**(2*h)) / (t**h * (1-port**2))
    r, s = odds(2), odds(3)
    weight = r**3 / (r**3 + s**2)
    d, e = s/(2*r), Q(1,2)
    assert all(0 < z < 1 for z in (d, e, weight))
    for h, ratio in ((2,r), (3,s)):
        assert weight*d**h / ((1-weight)*e**h) == ratio
    edges = {(0,4):Q(7,8), (1,5):Q(2,3), (2,8):Q(3,5), (3,9):Q(4,5),
             (4,5):f, (4,6):a, (5,6):a, (6,7):k, (7,8):t, (7,9):d, (8,9):e}
    # Delete the second parental edge to realize the first parent's weight.
    choices = (((4,6),(5,6)),((8,9),(7,9)))
    return edges, choices, (weight/2, (1-weight)/2)*2


def tied_checks():
    edges, choices, weights = tied_parameters()
    for pi, basis in ((PI,PHI), (UNIFORM,HADAMARD)):
        generator = transition((Q(0), Q(-2), Q(-2), Q(-3)), pi, basis)
        assert all(sum(row) == 0 and all(row[j] > 0 for j in range(4) if i != j)
                   for i,row in enumerate(generator))
        assert all(pi[i]*generator[i][j] == pi[j]*generator[j][i]
                   for i,j in product(range(4), repeat=2))
        def gen(s):
            return transition((Q(1), s**2, s**2, s**3), pi, basis)
        table = distribution(edges, choices, gen, (0,1,2,3), pi, weights)
        T = transform(table, basis)
        pairs = {pair:pair_moments(table,pi,basis,*pair) for pair in combinations(range(4),2)}
        assert all(next(star_scores(table,pi,basis,taxa,pairs),None) is not None
                   for taxa in combinations(range(4),3))
        norms, coeff = basis_norms(pi, basis), triples(pi, basis)
        assert all(len(set(pair_products(T, i))) == 1 for i in (1,2,3))
        for key in [(0,0,0,0), *SPLITS, (1,3,2,0), (1,1,3,3)]:
            assert T[key] == moment(table, basis, (0,1,2,3), key)
        for order in permutations(range(4)):
            reordered = relabel(T, order)
            assert decode(reordered, norms, coeff) == (
                "double triangle", permute_expected("double triangle", ((0,1),(2,3)), order))
            passed = edge_witness(T, order, 4) is None
            assert passed == (canonical(*order) == ((0,1),(2,3)))
        if pi == UNIFORM:
            assert all(not coeff[i,i,j] for i,j in product((1,2,3), repeat=2))
        else:
            assert any(coeff[i,i,j] for i,j in product((1,2,3), repeat=2))


if __name__ == '__main__':
    model_checks()
    ordinary_checks()
    pair_exception_check()
    tied_checks()
    algebra_checks()
    theta_check()
    print("Ordinary-state pruning, cut identities, tied pairs and the strict GTR collision passed.")
