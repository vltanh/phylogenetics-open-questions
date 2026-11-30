#!/usr/bin/env python3
"""Independent exact checks; no Lean compilation or kernel verification."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
import sympy as sp
from fibres import (C, SWAPS, certificate, compatible, determinant, encode,
                    observation, perturb, relabelled, validate)


def random_matrix(rng):
    while True:
        rows = []
        for _ in range(2):
            r = [rng.randint(1, 15) for _ in range(4)]
            rows.append([F(x, sum(r)) for x in r])
        a = [rows[0], rows[1], list(reversed(rows[1])), list(reversed(rows[0]))]
        if determinant(a):
            return a


def descendant_law(p, a, b, k, ell):
    return [[sum(p[i] * sum(a[i][j] * k[j][x] for j in range(4)) *
                  sum(b[i][j] * ell[j][y] for j in range(4)) for i in range(4))
             for y in range(len(ell[0]))] for x in range(len(k[0]))]


def symbolic_checks():
    t, x, y, a, b, c, d = sp.symbols("t x y a b c d")
    denom = 1 - 2 * t
    old = x * a * c + y * b * d
    new = (((1 - t) * x * c - t * y * d) * ((1 - t) * a + t * b)
           + ((1 - t) * y * d - t * x * c) * ((1 - t) * b + t * a)) / denom
    assert sp.cancel(new - old) == 0
    xp, yp = sp.symbols("xp yp")
    n1, n2 = (1 - t) * x * a - t * y * b, (1 - t) * xp * a - t * yp * b
    q1, q2 = (1 - t) * x - t * y, (1 - t) * xp - t * yp
    difference = sp.expand(n1 * q2 - n2 * q1)
    assert sp.expand(difference + t * (1 - t) * (a - b) * (x * yp - y * xp)) == 0
    for _, sigma in SWAPS:
        assert all(sigma[sigma[i]] == i and sigma[C[i]] == C[sigma[i]] for i in range(4))
    return 2


def main():
    count, strata = 0, {label: 0 for label, _ in SWAPS}
    rng = random.Random(20170307)
    k = [[F(i + j + 1, 3 * i + 6) for j in range(3)] for i in range(4)]
    ell = [[F(i + 1, 2 * i + 3), F(i + 2, 2 * i + 3)] for i in range(4)]
    for weights in product(range(1, 5), repeat=4):
        p = [F(x, sum(weights)) for x in weights]
        a, b = random_matrix(rng), random_matrix(rng)
        validate(p, a, b)
        collides = (p[0] == p[3] or p[1] == p[2] or
                    p[0] * p[2] == p[1] * p[3] or p[0] * p[1] == p[2] * p[3])
        assert collides == (len({p[i] / p[C[i]] for i in range(4)}) < 4)
        assert collides == any(compatible(p, s) for _, s in SWAPS)
        if not collides:
            assert certificate(p, a, b)["status"] == "separated-root-ratios"
            continue
        m = min([*p, *(p[i] * b[i][j] for i in range(4) for j in range(4))])
        eps = min(F(1, 4), m / 4)
        for label, sigma in SWAPS:
            if not compatible(p, sigma):
                continue
            models = []
            for t in (eps / 3, eps / 2, eps * F(3, 4)):
                n = perturb(p, a, b, sigma, t)
                validate(*n)
                assert observation(*n) == observation(p, a, b)
                assert descendant_law(*n, k, ell) == descendant_law(p, a, b, k, ell)
                assert not relabelled(n, (p, a, b))
                for earlier in models:
                    assert not relabelled(n, earlier)
                models.append(n)
                count += 1
                strata[label] += 1
    symbolic = symbolic_checks()
    result = {"root_vectors": 256, "exact_alternatives": count, "by_collision": strata,
              "symbolic_identities": symbolic, "descendant_emission_checks": count,
              "status": "all exact checks passed",
              "lean_compilation": "not run", "palomar_comparison": "not run"}
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(result, default=encode, indent=2) + "\n")
    print(json.dumps(result, default=encode))


if __name__ == "__main__":
    main()
