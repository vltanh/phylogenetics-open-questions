#!/usr/bin/env python3
"""Independent rational audit of the explicit weighted Householder construction.

Inputs are positive rational unit vectors; thus pi=w^2 and the construction uses
no floating point or numerical square-root approximations.
"""
from fractions import Fraction as F
from itertools import product
import json
import random


def audit(w):
    assert all(x > 0 for x in w) and sum(x*x for x in w) == 1
    n = len(w)
    a = max(range(n), key=lambda i: w[i])
    s, d = w[a], 1+w[a]
    pi = [x*x for x in w]
    modes = [i for i in range(n) if i != a]
    pole = [1/s if i == a else 1/d for i in range(n)]
    f = {j: [(F(i == j)/w[j])-w[j]*pole[i] for i in range(n)] for j in modes}
    checks = 0
    for j in modes:
        assert sum(pi[r]*f[j][r] for r in range(n)) == 0
        checks += 1
    for i,j in product(modes, repeat=2):
        assert sum(pi[r]*f[i][r]*f[j][r] for r in range(n)) == F(i == j)
        checks += 1
    for r,t in product(range(n), repeat=2):
        assert pi[t]*(1+sum(f[j][r]*f[j][t] for j in modes)) == F(r == t)
        checks += 1
    for i,j,k in product(modes, repeat=3):
        actual = sum(pi[r]*f[i][r]*f[j][r]*f[k][r] for r in range(n))
        formula = (F(i == j == k)/w[i]
                   -(F(i == j)*w[k]+F(i == k)*w[j]+F(j == k)*w[i])/d
                   -w[i]*w[j]*w[k]/(s*d*d))
        assert actual == formula
        assert actual > 0 if i == j == k else actual < 0
        checks += 1
    return checks


def main():
    rng = random.Random(3142026)
    families = [[F(1,2)]*4, [F(1,3),F(2,3),F(2,3)],
                [F(1,5),F(2,5),F(2,5),F(4,5)]]
    for n in range(3,9):
        for _ in range(30):
            while True:
                t = [F(rng.randint(1,13),rng.randint(3,17)) for _ in range(n-1)]
                q = sum(x*x for x in t)
                if q != 1:
                    break
            w = [abs((1-q)/(1+q))] + [2*x/(1+q) for x in t]
            rng.shuffle(w)
            families.append(w)
    count = sum(audit(w) for w in families)
    print(json.dumps({'status':'passed','rational_compositions':len(families),
                      'states':'3 through 8','exact_identities_and_signs':count,
                      'lean_compilation':'not run'},indent=2))


if __name__ == '__main__':
    main()
