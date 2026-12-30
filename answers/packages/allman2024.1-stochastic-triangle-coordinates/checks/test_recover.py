#!/usr/bin/env python3
"""Regression checks for the exact reconstruction implementation.

These checks exercise the executable algorithm. The cases include
an isolated feasible point, weak hybrid-edge boundaries, and very short tree
edges, where a floating-point sign test would be unreliable.
"""

from random import Random

import sympy as sp

from recover import Boundary, R, expressions, observe, orientation_fibres, solve, stochastic


def check_parameters(p):
    p = tuple(map(sp.Rational, p))
    assert stochastic(p)
    o = observe(p)
    result = solve(o)
    assert result.feasible, (p, result.reason)
    assert result.root_count <= 18 and result.cell_count <= 19
    _, polys, formulas = expressions(o)
    assert all(poly.degree() <= bound for poly, bound in zip(polys, (2, 2, 3, 4, 3, 4)))
    # The source parameters are recovered at their own scalar coordinate.
    source_r = p[4]-o[3]
    assert tuple(sp.cancel(f.subs(R, source_r)) for f in formulas) == p
    # An independently selected feasible witness reproduces all observables.
    witness_r, recovered = result.witness()
    assert stochastic(recovered), (p, witness_r, recovered)
    assert observe(recovered) == o, (p, witness_r)
    # Every returned rational cell representative has the asserted signs.
    for piece in result.pieces:
        if piece.sample.is_Rational:
            reconstructed = tuple(sp.cancel(f.subs(R, piece.sample)) for f in formulas)
            assert stochastic(reconstructed)
            assert observe(reconstructed) == o
    return result


def main():
    q = sp.Rational
    # Root numbering must ignore multiplicities when selecting an isolator.
    repeated = Boundary(q(1), q(2), sp.Poly((R**2-2)**2, R))
    assert sp.simplify(repeated.exact()-sp.sqrt(2)) == 0
    boundary = (q(1,3), q(1,2), q(2,3), q(3,4), q(4,5), 1, 1)
    result = check_parameters(boundary)
    # This admissible point is isolated: testing only open cells loses it.
    assert any(p.point and p.sample == q(2,15) for p in result.pieces)
    assert not any(not p.point and p.left.right < q(2,15) < p.right.left
                   for p in result.pieces)
    assert [(p.point, p.left.exact(), p.right.exact()) for p in result.pieces] == [
        (True, q(2, 15), q(2, 15)),
        (True, q(4, 15), q(4, 15)),
        (False, q(4, 15), q(1, 3)),
    ]
    all_placements = orientation_fibres(observe(boundary))
    assert {k for k, v in all_placements.items() if v.feasible} == {"a"}
    cases = [
        (q(1,2), q(1,2), q(1,2), q(1,2), q(1,2), q(1,2), q(1,2)),
        (q(2,3), q(3,5), q(1,2), q(2,5), q(4,5), 1, q(1,3)),
        (q(2,3), q(3,5), q(1,2), q(2,5), q(4,5), q(1,3), 1),
        (q(1,1000), q(999,1000), q(999,1000), q(1,3), q(2,3), 1, 1),
    ]
    rng = Random(20261129)
    cases += [tuple(q(rng.randrange(1,20),20) for _ in range(7)) for _ in range(12)]
    for p in cases:
        check_parameters(p)
    assert not solve((0,0,0,0,0,0)).feasible
    assert not solve((0,0,q(1,2),q(1,2),0,q(1,8))).feasible
    try:
        solve((0,0,"nan",0,0,0))
    except ValueError:
        pass
    else:
        raise AssertionError("non-rational input was accepted")
    print("Exact local recovery, isolated root, weak boundaries, placements and input checks passed.")


if __name__ == "__main__":
    main()
