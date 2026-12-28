"""Recheck exact maps, denominator cancellations, reflection, and separating witnesses."""

from ast import literal_eval
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import sys

import sympy as sp

import kingman

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import alignment
from ideals import (COORDINATES, REVERSE, SWAP, a, b, c, d, e, f, g, h, k, s, u,
                    affine_relations, forms, full_generators, graph_and_numerator,
                    known_affine_relations, load_parameterizations,
                    reduced_generators, union_generators, common_hypersurfaces, root_diagnostic, N, T, Y, R)

PARAMETERS = ROOT / "upstream/fiveCycleParams.m2"
GRAPHS = ROOT / "upstream/fiveCycleGraphs.m2"
EXPECTED = {
    PARAMETERS: "4a31cda1ed2310497f90ad4d57bc608f2daf63441de8cf157b3c403be246cb61",
    GRAPHS: "f6f89640ea989596360606004261f2871e9d98fb09694bb1c16d70bef22b108f",
}


def substitute_coordinates(expressions, parameterization):
    subs = dict(zip(u, parameterization))
    return [sp.expand(p.xreplace(subs)) for p in expressions]


def check_reflections(phi):
    t = sp.Symbol("t_1")
    graphs = literal_eval(GRAPHS.read_text().split("=",1)[1].strip().replace("{","[").replace("}","]"))
    assert tuple(tuple(tuple(edge) for edge in row if isinstance(edge[1], int)) for row in graphs) == kingman.EDGES
    names = dict(zip("ABCDE", "AEDCB"))
    names.update({-1: -1, 0: 0, 1: 4, 2: 3, 3: 2, 4: 1})
    for other, core in {**REVERSE, 2: 1, 6: 6}.items():
        assert {tuple(names[v] for v in edge) for edge in graphs[core]} == {
            tuple(edge) for edge in graphs[other]
        }
        left = [phi[core][u.index(SWAP[symbol])] for symbol in u]
        right = phi[other]
        left_x = sorted(set().union(*(p.free_symbols for p in left)) - {t}, key=str)
        right_x = sorted(set().union(*(p.free_symbols for p in right)) - {t}, key=str)
        for targets in permutations(right_x):
            base = dict(zip(left_x, targets))
            for change_t in (t, 1-t):
                relabel = {**base, t: change_t}
                if all(sp.expand(lhs.xreplace(relabel) - rhs) == 0 for lhs, rhs in zip(left, right)):
                    print(f"im{core} -> im{other}: {relabel}")
                    break
            else:
                continue
            break
        else:
            raise AssertionError(f"failed exact reflection im{core} -> im{other}")


def check_model_reduction(phi):
    t = sp.Symbol("t_1")
    x1, x2, x3, x4, x5 = sp.symbols("x_1:6")
    y = (1 - t)*x5
    z = x1**6
    x = x3
    bb = x4
    n = t * bb * x**3
    last = z*x**3*bb*(t + x**3*bb**2*y)
    source_form = (n+y, bb, t-n, n+bb*y, bb*t-n, t*x-n,
                   bb*t*x-n, n+bb**3*y, last)
    np = (3*t*x2**6*x**3*bb - 2*y*x**6*bb**3)/5
    kp = bb*t*x**3 - 2*np/3 + y*x**6*bb**3/3
    incoming_form = (np+y, bb, t-np, np+bb*y, bb*t-np, t*x-np,
                     bb*t*x-np, np+bb**3*y, kp)
    qq = y*x2**6*bb**3
    vv = t*x1*x2
    arc_form = (y-qq, bb, t+qq, bb*y-qq, bb*t+qq, vv+qq,
                bb**3*y-qq, bb*vv+qq, bb*x2**2*vv+qq)
    for index, expected in ((0, source_form), (4, incoming_form), (5, arc_form)):
        values = substitute_coordinates(forms(index), phi[index])
        assert all(sp.expand(v-w) == 0 for v, w in zip(values, expected)), index


def check_hypersurfaces():
    num0 = reduced_generators(0)[-1]
    num4 = reduced_generators(4)[-1]
    num5 = reduced_generators(5)[-1]
    for equation, value in zip((num0, num4, num5), (24, 128, 16)):
        assert equation.subs({a: 1, b: 1, c: 2, d: 3, f: 4, k: 5}) == value
    print("Reduced affine hypersurface degrees:",
          [sp.Poly(p, *COORDINATES).total_degree() for p in (num0, num4, num5)])


def check_shared_charts():
    F, G, H = common_hypersurfaces()
    A = 3*T**4*R**3 + Y*(N**2*T**4 + N*b*R**3*T**2 + b**2*R**6)
    assert sp.expand(A * F + R**3 * G + T**6 * H) == 0
    for j, q, r, equation in ((0, 0, 1, F), (4, sp.Rational(2, 5), sp.Rational(3, 5), G),
                              (5, 1, 1, H)):
        w1, w2 = (h-q*k, g+q*k) if j == 5 else (g+q*k, h-q*k)
        change = (a-q*k, b, c+q*k, d-q*k, e+q*k, f+q*k, w1, w2, r*k)
        proposed = dict(zip(COORDINATES, change))
        actual = dict(zip(COORDINATES, forms(0)))
        assert all(sp.expand(z.xreplace(actual) - p) == 0 for z, p in zip(change, forms(j)))
        graphs, _ = graph_and_numerator(j)
        gg, hh, ii = graph_and_numerator(0)[0]
        for lhs, rhs in zip(graphs, (gg, ii, hh) if j == 5 else (gg, hh, ii)):
            assert sp.expand(lhs.xreplace(proposed) - rhs) == 0
        assert sp.expand(reduced_generators(j)[-1].xreplace(proposed) - equation) == 0
    for point, expected in [((3, 2, -1, 4, -1, 3), (0, -7, 7)),
                            ((1, 2, 1, 2, 1, 14), (2, 0, -14))]:
        subs = dict(zip((a, b, c, d, f, k), point))
        assert tuple(z.xreplace({p: sp.Integer(q) for p, q in subs.items()})
                     for z in (F, G, H)) == expected
    print("PASS common coordinates, graph equality, primitive syzygy and nondivisibility witnesses")


def check_real_table(phi):
    x1, x2, x3, x4, x5 = sp.symbols("x_1:6")
    t = sp.Symbol("t_1")
    y = (1-t)*x5
    for j in (0, 1, 4, 5, 6):
        row = dict(zip(u, phi[j]))
        q = dict(zip(COORDINATES, substitute_coordinates(forms(0), phi[j])))
        assert all(v == 0 for v in substitute_coordinates(known_affine_relations(0), phi[j]))
        residual = graph_and_numerator(0)[0][-1].xreplace(q)
        direction = 18*(u[9]-u[10]).xreplace(row)
        if j == 1:
            w = (x1**6-1)*(x3*t*x2+x3**3*y)
            assert sp.expand(residual - w/3) == sp.expand(direction - w) == 0
            continue
        if j == 6:
            w = (1-x1**2)*x1*x2*(t*x3+x2**2*(1-t)*x4)
            assert sp.expand(residual - w) == sp.expand(direction) == 0
            continue
        r = x1*x2 if j == 5 else x3
        x = x2 if j == 5 else r
        v = t*r
        M = x4*t*r**3
        value = y*x4**3*r**6
        m, K = {0: (M, x1**6*(M+value)),
                4: (M*(x2**6+2)/3, 3*M+value-2*M*(x2**6+2)/3),
                5: (x4*v*x2**2, x4*v*x2**2+y*x4**3*x2**6)}[j]
        extra = (1-x1**6)*(M+value) if j == 0 else 0
        assert sp.expand(direction - (x4*(3*v*(1-x**2)+x4**2*y*(1-x**6))+extra)) == 0
        for lhs, rhs in zip((Y, N, T, R, b, k), ((x4-1)*y, (x4-1)*m, (x4-1)*t, (x4-1)*v, x4, K)):
            assert sp.expand(lhs.xreplace(q) - rhs) == 0
        assert sp.expand(residual) == 0
    # A common point of all the adjacent real closures at an edge probability of one.
    boundary = [phi[0], phi[4], phi[5]]
    changes = [{x1: 1}, {x2: 1}, {x1: 1, x2: x3}]
    rows = [[sp.expand(p.xreplace(sub)) for p in v] for sub, v in zip(changes, boundary)]
    assert rows[0] == rows[1] == rows[2]
    print("PASS orientation, real chart inputs and common boundary specialization")


def check_pointwise(phi):
    generators = {j: full_generators(j) for j in (*REVERSE, *REVERSE.values())}
    scores = {j: root_diagnostic(j) for j in generators}
    nearby = {False: (0, 4, 5), True: (3, 8, 7)}
    union = {ref: union_generators(ref) for ref in nearby}
    expected = [(0, -1, -1), (1, 0, 1), (-1, 1, 0)]
    params = (*sp.symbols("x_1:7"), sp.Symbol("t_1"))
    for values in ([sp.Rational(i + 1, i + 6) for i in range(1, len(params)+1)],
                   [sp.Rational(1, 2)]*len(params),
                   [1-sp.Rational(1, 2**(i+1)) for i in range(8, 8+len(params))]):
        point = dict(zip(params, values))
        for j in range(9):
            row = {v: p.xreplace(point) for v, p in zip(u, phi[j])}
            for own, equations in generators.items():
                assert all(z.xreplace(row) == 0 for z in equations) == (own == j)
                assert (scores[own].xreplace(row) == 0) == (own == j)
            for ref, triples in nearby.items():
                assert all(z.xreplace(row) == 0 for z in union[ref]) == (j in triples)
                if j in triples:
                    qs = dict(zip(COORDINATES, (p.xreplace(row) for p in forms(triples[0]))))
                    signs = tuple(sp.sign(w.xreplace(qs)) for w in common_hypersurfaces())
                    assert signs == expected[triples.index(j)]
    print("PASS root and union membership, signs and reflected orientation at interior test points")


def main():
    for path, digest in EXPECTED.items():
        assert sha256(path.read_bytes()).hexdigest() == digest
    phi = load_parameterizations(PARAMETERS)
    assert set(phi) == set(range(9))
    alignment.check(phi)
    kingman.check(phi)
    check_model_reduction(phi)
    check_shared_charts()
    check_real_table(phi)
    check_pointwise(phi)
    check_reflections(phi)
    check_hypersurfaces()
    cases = (0, 3, 4, 5, 7, 8)
    for model in cases:
        affine = known_affine_relations(model)
        assert len(affine_relations(phi[model])) == len(affine) == 6
        lin = sp.Matrix([sp.linear_eq_to_matrix([p], *u)[0].tolist()[0]
                         for p in (*affine, *forms(model))])
        assert lin.det() != 0
        assert all(x == 0 for x in substitute_coordinates(affine, phi[model]))
        coords = substitute_coordinates(forms(model), phi[model])
        graph, numerator = graph_and_numerator(model)
        for relation in (*graph, numerator):
            # Evaluate exactly on the source parametrization. Intermediates
            # stay small because substitutions occur in compressed coordinates.
            # Normalize the polynomial coefficients before multiplying high powers.
            subs = dict(zip(COORDINATES, coords))
            parameters = sorted(set().union(*(p.free_symbols for p in coords)), key=str)
            qs = {symbol: sp.Poly(poly, *parameters) for symbol, poly in subs.items()}

            def poly_eval(expr):
                if expr.is_Number:
                    return sp.Poly(expr, *parameters)
                if expr.is_Symbol:
                    return qs[expr]
                if expr.is_Add:
                    return sum(map(poly_eval, expr.args), sp.Poly(0, *parameters))
                if expr.is_Mul:
                    return sp.prod(map(poly_eval, expr.args))
                base, power = expr.args
                return poly_eval(base)**int(power)

            assert poly_eval(relation).is_zero, (model, relation)
        assert len(full_generators(model)) == 10

    params = sp.symbols('x_1:7')
    t = sp.Symbol('t_1')
    point = {p: sp.Rational(i + 2, i + 7) for i, p in enumerate(params)}
    point[t] = sp.Rational(2, 7)
    recorded = {
        0: (0,94,95,52,62,74,91,36,61),
        3: (95,27,80,0,83,40,89,20,95),
        4: (56,25,31,54,0,75,19,50,47),
        5: (34,10,81,29,63,0,93,52,52),
        7: (26,3,80,57,61,83,93,0,95),
        8: (98,30,10,7,47,36,75,1,0),
    }
    witness_maps = [dict(zip(u, (p.subs(point) for p in phi[j]))) for j in range(9)]
    for own, expected in recorded.items():
        relation = reduced_generators(own)[-1]
        observed = []
        for rival in witness_maps:
            compressed = [p.subs(rival) for p in forms(own)]
            value = relation.xreplace(dict(zip(COORDINATES, compressed)))
            p, q = value.as_numer_denom()
            observed.append(int(p) * pow(int(q), -1, 101) % 101)
        assert tuple(observed) == expected
        assert [j for j, n in enumerate(observed) if n == 0] == [own]
    print("PASS exact substitutions, taxon reflections and directed rival-root witnesses")


if __name__ == "__main__":
    main()
