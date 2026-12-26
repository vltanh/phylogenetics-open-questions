"""Exact positive-parameter recovery, paired reflections, and strict boundaries."""

from fractions import Fraction
from itertools import permutations
from hashlib import sha256
import re
from pathlib import Path
from random import Random
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from images import REFLECTED, recover
from labeled import LABELS, recover_labeled, permute, windows, marginal, split
from certify import certify_topology
from kingman import check as check_kingman
from coordinates import SWAP, affine_coordinates, u

SOURCE = Path(__file__).resolve().parents[1] / "upstream/fiveCycleParams.m2"


def load_parameterizations():
    assert sha256(SOURCE.read_bytes()).hexdigest() == (
        "4a31cda1ed2310497f90ad4d57bc608f2daf63441de8cf157b3c403be246cb61"
    )
    x0 = sp.Symbol("x_0")
    return {
        int(j): tuple(sp.sympify(p.strip().replace("^", "**")).subs(x0, 1)
                      for p in body.split(",") if p.strip())[1:]
        for j, body in re.findall(r"im(\d+)\s*=\s*\{([^{}]+)\}", SOURCE.read_text())
    }


def affine_codimension(phi):
    params = sorted(set().union(*(p.free_symbols for p in phi)), key=str)
    polys = [sp.Poly(p, *params) for p in (sp.S.One, *phi)]
    terms = set().union(*(set(poly.monoms()) for poly in polys))
    coefficients = sp.Matrix([[p.coeff_monomial(term) for p in polys] for term in terms])
    return 16 - coefficients.rank()


def source_point(probabilities, assignment):
    return [p.subs(assignment) for p in probabilities]


def check_coordinate_basis(phi):
    for j in (0, 1, 4, 5, 6):
        affine, coordinates = affine_coordinates(j)
        assert len(affine) == affine_codimension(phi[j])
        assert sp.linear_eq_to_matrix([*affine, *coordinates], *u)[0].det()
        observed = dict(zip(u, phi[j]))
        assert all(sp.expand(p.xreplace(observed)) == 0 for p in affine)
    t = sp.Symbol("t_1")
    for other, (model, rename, flip) in REFLECTED.items():
        substitution = {sp.Symbol(k): sp.Symbol(v) for k, v in rename.items()}
        if flip:
            substitution[t] = 1-t
        for i, symbol in enumerate(u):
            source = phi[model][u.index(SWAP[symbol])].xreplace(substitution)
            assert sp.expand(source - phi[other][i]) == 0


def check_lean_coordinates():
    """Compare the explicit Lean vectors to the affine coordinate matrices."""
    path = SOURCE.parent.parent/"lean/FiveCycleImages/FullDefs.lean"
    text = path.read_text()

    def parse(name, args):
        block = re.search(r"def "+name+r" .*?!\[([^\]]+)\]", text, re.S).group(1)
        env = {f"v{i}": arg for i, arg in enumerate(args)}
        return [sp.sympify(re.sub(r"[uq] (\d+)", r"v\1", a.strip()), locals=env)
                for a in block.split(",")]

    assert tuple(parse("mirror", u)) == tuple(SWAP[x] for x in u)
    for j in (0, 1, 4, 5, 6):
        affine, coords = affine_coordinates(j)
        assert parse(f"reduce{j}", u) == coords
        q = sp.symbols(f"q0:{len(coords)}")
        matrix, rhs = sp.linear_eq_to_matrix(
            [*affine, *(s-v for s, v in zip(coords, q))], *u)
        expected = matrix.inv()*rhs
        assert list(expected) == parse(f"expand{j}", q)
    print("PASS Lean coordinates, affine inverse and reflection against exact matrices")


def check_compressed_maps(phi):
    t = sp.Symbol("t_1")
    x1, x2, x3, x4, x5 = sp.symbols("x_1:6")
    b = x3
    y = (1-t)*x5
    w = t*x2
    g = b*w+y*b**3
    first = (y*(1-b**3), b, t+y*b**3, b*y*(1-b**2), b*t+y*b**3,
             w+y*b**3, g, x1**6*g)
    b = x1*x2
    y = (1-t)*x4
    r = t*x3
    n = b*r*x1**2
    sixth = (n+y, b, t-n, r-n, n+b*y, b*t-n, b*r-n, n+b*x2**2*y)
    b, x, y = x4, x3, (1-t)*x5

    def pair(n, k):
        return (n+y, b, t-n, n+b*y, b*t-n, t*x-n, b*t*x-n, n+b**3*y, k)

    stem = pair(b*t*x**3, x1**6*x**3*b*(t+x**3*b**2*y))
    n4 = (3*t*x2**6*x**3*b-2*y*x**6*b**3)/5
    fourth = pair(n4, b*t*x**3-2*n4/3+y*b**3*x**6/3)
    v, p = t*x1*x2, y*b**3*x2**6
    fifth = (y-p, b, t+p, b*y-p, b*t+p, v+p, b**3*y-p, b*v+p, b*x2**2*v+p)
    for model, predicted in ((0, stem), (1, first), (4, fourth), (5, fifth), (6, sixth)):
        _, coords = affine_coordinates(model)
        raw = dict(zip(u, phi[model]))
        assert all(sp.expand(left.xreplace(raw)-right) == 0
                   for left, right in zip(coords, predicted))


def check_marginals():
    """Compare every quartet coefficient with the cherry-based projection."""
    path = SOURCE.parent.parent / "lean/FiveCycleImages/PhysicalDefs.lean"
    text = path.read_text().split("def quartet (u : CF)", 1)[1].split("def strictOrder", 1)[0]
    rows = re.findall(r"u \d+(?:\+u \d+){4}", text)
    assert len(rows) == 15
    for i, omit in enumerate(LABELS):
        first, *rest = [v for v in LABELS if v != omit]
        triplet = marginal(u, omit)
        for j, partner in enumerate(rest):
            source = triplet[split((first, partner), frozenset(LABELS)-{omit})]
            assert source == sum(u[int(k)] for k in re.findall(r"u (\d+)", rows[3*i+j]))


def check_labeled(phi):
    expected_reverse = (3, 2, 1, 0, 8, 7, 6, 5, 4)
    assignment = {symbol: sp.Rational(i+2, i+9)
                  for i, symbol in enumerate(sp.symbols("t_1 x_1 x_2 x_3 x_4 x_5 x_6"))}
    for j in range(9):
        observed = source_point(phi[j], assignment)
        assert windows(observed) == (j,)
        for names in permutations(LABELS):
            labeled = permute(observed, names)
            order = "".join(LABELS[names.index(x)] for x in LABELS)
            reverse = order[:1]+order[1:][::-1]
            expected_index = j if order < reverse else expected_reverse[j]
            result = recover_labeled(labeled)
            assert result is not None, (j, names)
            canonical, index, recovered = result
            assert (canonical, index) == (min(order, reverse), expected_index)
            epsilon = Fraction(1, 10**10)
            perturbed = list(map(Fraction, labeled))
            perturbed[0] += epsilon
            perturbed[1] -= epsilon
            assert certify_topology(perturbed, epsilon) == (canonical, index)
            assert certify_topology(perturbed, 1) is None
            truth = {sp.Symbol(k): v for k, v in recovered.items()}
            assert tuple(p.xreplace(truth) for p in phi[index]) == permute(labeled, canonical)
    assert recover_labeled([sp.Rational(1, 15)]*15) is None
    assert certify_topology([Fraction(1, 15)]*15, 0) is None
    print("PASS labeled orders, hybrid nodes, roots, physical reconstruction and open signs")


def main():
    phi = load_parameterizations()
    check_kingman(phi)
    check_coordinate_basis(phi)
    check_lean_coordinates()
    check_marginals()
    check_compressed_maps(phi)
    random = Random(46704)
    for j in range(9):
        domain = sorted(set().union(*(p.free_symbols for p in phi[j])), key=str)
        for _ in range(12):
            truth = {symbol: sp.Rational(random.randrange(1, 17), 17) for symbol in domain}
            observed = source_point(phi[j], truth)
            result = recover(j, observed)
            assert result is not None
            assert set(result) == set(map(str, truth))
            assert all(sp.simplify(result[str(symbol)]-value) == 0
                       for symbol, value in truth.items()), (j, truth, result)
            assert windows(observed) == (j,)
            mutated = list(observed)
            mutated[0] += Fraction(1, 10000)
            assert recover(j, mutated) is None

        base = dict.fromkeys(domain, sp.Rational(1, 2))
        assert recover_labeled(source_point(phi[j], base))[:2] == ("ABCDE", j)
        assert certify_topology(source_point(phi[j], base), Fraction(1, 10**5)) == ("ABCDE", j)
        for edge_case in (sp.Rational(1, 10**6), 1-sp.Rational(1, 10**6)):
            near = source_point(phi[j], dict.fromkeys(domain, edge_case))
            assert recover_labeled(near)[:2] == ("ABCDE", j)
        for value in (0, 1):
            for x in domain:
                changed = {**base, x: value}
                boundary = source_point(phi[j], changed)
                assert recover(j, boundary) is None, (j, x, value)
                assert recover_labeled(boundary) is None, (j, x, value)
        first_edge = next(x for x in domain if str(x).startswith("x_"))
        beyond = source_point(phi[j], {**base, first_edge: sp.Rational(101, 100)})
        assert all(p > 0 for p in beyond) and sum(beyond) == 1
        assert recover(j, beyond) is None

    cross = {symbol: sp.Rational(i+2, i+9)
             for i, symbol in enumerate(sp.symbols("t_1 x_1 x_2 x_3 x_4 x_5 x_6"))}
    for j in range(9):
        observed = source_point(phi[j], cross)
        assert [k for k in range(9) if recover(k, observed) is not None] == [j]
    end0 = source_point(phi[0], {**cross, sp.Symbol("x_1"): 1})
    end4 = source_point(phi[4], {**cross, sp.Symbol("x_2"): 1})
    assert end0 == end4 and recover_labeled(end0) is None
    assert certify_topology(end0, 0) is None
    print("PASS direct recovery, corruptions, boundaries and positive nonphysical vectors")
    check_labeled(phi)


if __name__ == "__main__":
    main()
