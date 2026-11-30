#!/usr/bin/env python3
"""Independent literal graph and JC matrix certificates; no project imports."""
from fractions import Fraction as Q
from itertools import product
import json
import sympy as sp

EDGES = {(6,5),(6,4),(5,2),(5,4),(4,3),(3,0),(3,1)}


def ancestors(edges, leaf):
    result = {leaf}
    while True:
        new = result | {u for u,v in edges if v in result}
        if new == result:
            return result
        result = new


def main():
    assert all(u > v for u,v in EDGES)
    for vertex in range(7):
        expected = (0,2) if vertex == 6 else (2,1) if vertex == 4 else (1,2) if vertex in [3,5] else (1,0)
        assert (sum(v == vertex for _,v in EDGES), sum(u == vertex for u,_ in EDGES)) == expected
    for retained in [(6,4),(5,4)]:
        switched = {e for e in EDGES if e[1] != 4 or e == retained}
        anc = [ancestors(switched,x) for x in range(7)]
        assert all(6 in a for a in anc)
        assert (anc[0]&anc[1])-anc[2]
        assert not (anc[0]&anc[2])-anc[1]
        assert not (anc[1]&anc[2])-anc[0]
    x = sp.Symbol("x")
    matrix = sp.Matrix(4,4,lambda i,j:(1+3*x)/16 if i == j else (1-x)/16)
    assert sp.factor(matrix.det()) == x**3/256
    assert all(sp.simplify(sum(matrix[i,j] for j in range(4))-Q(1,4)) == 0 for i in range(4))
    n = 0
    for q,alpha in product([Q(0),Q(1,7),Q(1,2),Q(5,6),Q(1)], repeat=2):
        z = (1-alpha)*q*(1-q)
        weights = (q-z,1-q-z,2*z)
        assert min(weights) >= 0 and sum(weights) == 1
        assert q-z == q*q+alpha*q*(1-q)
        n += 1
    print(json.dumps({"literal_switchings":2,"degree_certificates":7,
                      "exact_routing_weight_cases":n,"symbolic_JC_determinant":True,
                      "exact_JC_row_marginals":4},indent=2))


if __name__ == "__main__":
    main()
