#!/usr/bin/env python3
"""Independent exact checks of the new finite-sum identities and channel bounds."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import random
from certify import verify_certificate


def inner(pi, a, b):
    return sum((p*x*y for p, x, y in zip(pi, a, b)), Q(0))


def density_experiment(pi, kernel):
    assert all(sum(row) == 1 and all(x >= 0 for x in row) for row in kernel)
    cols = list(zip(*kernel))
    mass = [sum(p*x for p, x in zip(pi, col)) for col in cols]
    densities = [[x/z for x in col] if z else [Q(1)]*len(pi)
                 for col, z in zip(cols, mass)]
    return mass, densities


def information(pi, kernel):
    mass, densities = density_experiment(pi, kernel)
    return sum(w*sum(p*(f-1)**2 for p, f in zip(pi, d))
               for w, d in zip(mass, densities))


def joint_kernel(a, b):
    return [[x*y for x in row_a for y in row_b] for row_a, row_b in zip(a, b)]


def check_pair(pi, a, b):
    p, f = density_experiment(pi, a)
    q, g = density_experiment(pi, b)
    L = max(1/x for x in pi)
    C = 7*L*L
    di, dj = information(pi, a), information(pi, b)
    jt = information(pi, joint_kernel(a, b))
    assert jt <= di+dj+C*di*dj
    accum = Q(0)
    saw_zero = False
    for x, y in product(range(len(p)), range(len(q))):
        u, v = [h-1 for h in f[x]], [h-1 for h in g[y]]
        A, B, c = inner(pi, u, u), inner(pi, v, v), inner(pi, u, v)
        d = inner(pi, [h*h for h in u], v)
        e = inner(pi, u, [h*h for h in v])
        V = inner(pi, [s*t for s, t in zip(u, v)], [s*t for s, t in zip(u, v)])
        z = inner(pi, f[x], g[y])
        N = A+B+2*c+2*d+2*e+V-c*c
        assert z == 1+c and N >= 0
        h = N/z if z else Q(0)
        if z == 0:
            saw_zero = True
            assert N == 0
        linear = A+B+2*c+2*d+2*e-c*(A+B)
        remainder = (1-c)*(V-c*c)-2*c*c-2*c*d-2*c*e+c*c*h
        assert h-linear == remainder
        assert h <= linear+C*A*B
        accum += p[x]*q[y]*linear
    assert accum == di+dj
    return saw_zero


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for x in range(n+1):
            for rest in compositions(n-x, k-1):
                yield (x,)+rest


def broadcast_step(M, kernel, b):
    q = len(M)
    child = [[sum(M[i][j]*kernel[j][x] for j in range(q))
              for x in range(len(kernel[0]))] for i in range(q)]
    answer = [[Q(1)] for _ in range(q)]
    for _ in range(b):
        answer = joint_kernel(answer, child)
    return answer


def main():
    count, zero_count = 0, 0
    rows = [[Q(a, 3), Q(3-a, 3)] for a in range(4)]
    kernels = [list(k) for k in product(rows, repeat=2)]
    for pi in ([Q(1, 2)]*2, [Q(1, 3), Q(2, 3)]):
        for a, b in product(kernels, repeat=2):
            zero_count += check_pair(pi, a, b)
            count += 1
    rows3 = [[Q(int(i == j)) for i in range(3)] for j in range(3)]
    kernels3 = [list(k) for k in product(rows3, repeat=3)]
    for a, b in product(kernels3, repeat=2):
        zero_count += check_pair([Q(1, 6), Q(1, 3), Q(1, 2)], a, b)
        count += 1
    rng = random.Random(29112026)
    for _ in range(180):
        q = rng.randrange(2, 6)
        raw = [rng.randrange(1, 8) for _ in range(q)]
        pi = [Q(x, sum(raw)) for x in raw]
        cols = rng.randrange(2, 5)
        rows = [[Q(x, 4) for x in r] for r in compositions(4, cols)]
        a, b = [[rng.choice(rows) for _ in range(q)] for _ in range(2)]
        zero_count += check_pair(pi, a, b)
        count += 1
    root = Path(__file__).resolve().parent
    data = json.loads((root/'colouring3.json').read_text())
    cert = verify_certificate(data)
    pi, M = [Q(x) for x in data['prior']], [[Q(x) for x in row] for row in data['matrix']]
    t, L, gamma = [Q(data[k]) for k in ('retention', 'L', 'gamma')]
    kernel = [[1-t]+[t if i == j else Q(0) for j in range(3)] for i in range(3)]
    for depth in range(3):
        info = information(pi, kernel)
        assert info <= gamma**depth*t*2
        for i, j in product(range(3), repeat=2):
            tv = sum(abs(x-y) for x, y in zip(kernel[i], kernel[j]))/2
            assert tv*tv <= L*info
            assert tv*tv <= L*gamma**depth*t*2
        if depth < 2:
            kernel = broadcast_step(M, kernel, 2)
    print(json.dumps({'experiment_pairs': count, 'pairs_with_zero_normalizer': zero_count,
                      'broadcast_depths': [0, 1, 2], 'rational_certificate': cert,
                      'status': 'passed; independent finite checks, not Lean compilation'}, indent=2))


if __name__ == '__main__':
    main()
