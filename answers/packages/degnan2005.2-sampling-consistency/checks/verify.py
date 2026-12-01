#!/usr/bin/env python3
"""Exact independent finite checks; never a replacement for the uniform proof."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from recognize import recognize, check_certificate, initial_rule


def mmul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def direct_jets(a, b, c, x, y, z, pair):
    # Five actual set-partition states: 1|2|3, 12|3, 13|2, 23|1, 123.
    Q = [[-a-b-c, a, b, c, 0], [0, -x, 0, 0, x],
         [0, 0, -y, 0, y], [0, 0, 0, -z, z], [0, 0, 0, 0, 0]]
    v = [[1], [1], [1], [1], [0]]
    v[pair + 1] = [0]
    jets = [F(1)]
    for _ in range(8):
        v = mmul(Q, v)
        jets.append(v[0][0])
    return jets


def d2(a, b, c, y, z):
    return a*(a+b+c)-b*y-c*z-a*a


def d3(a, b, c, y, z):
    return -a*(a+b+c)**2+b*y*(a+b+c+y)+c*z*(a+b+c+z)+a**3


def local_rule(a, b, c, x, y, z):
    return ((a == 0 or x == b == c) and (b == 0 or y == a == c)
            and (c == 0 or z == a == b))


def run():
    count = 0
    for a, b, c, x, y, z in product(map(F, range(4)), repeat=6):
        jets = [direct_jets(a,b,c,x,y,z,p) for p in range(3)]
        targets = [a,b,c]
        compatible = all(j[2] == r*r and j[3] == -r**3 for j,r in zip(jets, targets))
        assert compatible == local_rule(a,b,c,x,y,z)
        assert jets[0][2] == a*a + d2(a,b,c,y,z)
        assert jets[0][3] == -a**3 + d3(a,b,c,y,z)
        assert d3(a,b,c,y,z)+(3*a+b+c)*d2(a,b,c,y,z) == b*(y-a)**2+c*(z-a)**2
        if compatible:
            assert all(v == (-r)**k for j,r in zip(jets, targets) for k,v in enumerate(j))
        count += 1
    calibrations = 0
    for a,b,c in product(map(F, range(1,6)), repeat=3):
        x,y,z = b*c/a, a*c/b, a*b/c
        jets = [direct_jets(a,b,c,x,y,z,p) for p in range(3)]
        assert all(j[2] == r*r for j,r in zip(jets, [a,b,c]))
        assert all(j[3] == -r**3 for j,r in zip(jets, [a,b,c])) == (a==b==c)
        calibrations += 1
    matrices = 0
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        for rates in product(range(3), repeat=len(pairs)):
            q = [[0]*n for _ in range(n)]
            for (i,j),r in zip(pairs,rates): q[i][j] = q[j][i] = r
            expected = all(initial_rule(q[i][j],q[i][k],q[j][k]) for i,j,k in combinations(range(n),3))
            result = recognize(q)
            assert result["valid"] == expected
            assert check_certificate(q, result)
            matrices += 1
    return {"six_rate_cases": count, "positive_calibrations": calibrations,
            "symmetric_matrices": matrices, "max_generator_order_checked": 8,
            "status": "passed", "lean_compiled": False}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
