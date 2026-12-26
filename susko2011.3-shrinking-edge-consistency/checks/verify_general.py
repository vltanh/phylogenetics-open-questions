#!/usr/bin/env python3
"""Exact independent checks of the unrestricted fitted-Markov extension."""
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial
from random import Random
import json


def det(a):
    r = len(a)
    total = F(0)
    for p in permutations(range(r)):
        sign = (-1) ** sum(p[i] > p[j] for i in range(r) for j in range(i + 1, r))
        term = F(sign)
        for i in range(r):
            term *= a[i][p[i]]
        total += term
    return total


def mm(a, b):
    return [[sum((x * y for x, y in zip(row, col)), F(0))
             for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def diagonal(p):
    return [[x if i == j else F(0) for j in range(len(p))] for i, x in enumerate(p)]


def law(h, a, b, c, d, topology=0):
    r = len(h)
    order = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 2, 1))[topology]
    i, j, k, l = order
    return {x: sum((h[u][v] * a[u][x[i]] * b[u][x[j]] * c[v][x[k]] * d[v][x[l]]
                    for u, v in product(range(r), repeat=2)), F(0))
            for x in product(range(r), repeat=4)}


def pair(p, i, j, r):
    out = [[F(0) for _ in range(r)] for _ in range(r)]
    for x, mass in p.items():
        out[x[i]][x[j]] += mass
    return out


def gaps(p, r):
    z = lambda i, j: det(pair(p, i, j, r))
    return z(0, 1) * z(2, 3) - z(0, 3) * z(1, 2), z(0, 1) * z(2, 3) - z(0, 2) * z(1, 3)


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def signal(h, a, b, c, d):
    return prod(det(x) for x in (a, b, c, d)) * (prod(map(sum, h)) * prod(map(sum, zip(*h))) - det(h)**2)


def normal(weights):
    total = sum(weights)
    return [F(x, total) for x in weights]


def kernel(rng, r):
    return [normal([rng.randint(1, 7) for _ in range(r)]) for _ in range(r)]


def equal_input(pi, z):
    return [[(z if i == j else 0) + (1-z)*pi[j] for j in range(len(pi))]
            for i in range(len(pi))]


def l1(p, q):
    return sum(abs(p[x]-q[x]) for x in p)


def run():
    rng = Random(20110329)
    tally = dict(arbitrary_joint_models=0, pair_matrix_identities=0, determinant_gap_identities=0,
                 singular_wrong_models=0, determinant_lipschitz=0, stationary_signal=0,
                 five_leaf_marginals=0, full_pattern_witnesses=0, negative_signal=0)
    for r in (2, 3, 4):
        for case in range(6):
            flat = normal([rng.randint(0, 5) for _ in range(r*r)])
            h = [flat[i*r:(i+1)*r] for i in range(r)]
            a, b, c, d = [kernel(rng, r) for _ in range(4)]
            if case % 2 == 0:
                b[-1] = b[0][:]  # singular pendant; allowed in fitted models
            p = law(h, a, b, c, d)
            assert sum(p.values()) == 1 and min(p.values()) >= 0
            tally['arbitrary_joint_models'] += 1
            expected = {(0,1): mm(mm(transpose(a), diagonal(list(map(sum, h)))), b),
                        (0,2): mm(mm(transpose(a), h), c),
                        (0,3): mm(mm(transpose(a), h), d),
                        (1,2): mm(mm(transpose(b), h), c),
                        (1,3): mm(mm(transpose(b), h), d),
                        (2,3): mm(mm(transpose(c), diagonal(list(map(sum, zip(*h))))), d)}
            for ij, mat in expected.items():
                assert pair(p, *ij, r) == mat
                tally['pair_matrix_identities'] += 1
            assert gaps(p, r) == (signal(h,a,b,c,d),)*2
            tally['determinant_gap_identities'] += 1
            for t in (1,2):
                q = law(h, a, b, c, d, t)
                assert gaps(q, r)[t-1] == 0
                if case % 2 == 0:
                    tally['singular_wrong_models'] += 1
                for i,j in expected:
                    assert abs(det(pair(p,i,j,r))-det(pair(q,i,j,r))) <= factorial(r)*r*l1(p,q)
                    tally['determinant_lipschitz'] += 1
        pi = normal(list(range(1,r+1)))
        for z in (F(0),F(1,4),F(3,4),F(15,16),F(1)):
            y = equal_input(pi,z)
            a,b,c,d = [equal_input(pi,F(j,7)) for j in (1,2,3,5)]
            h=mm(diagonal(pi),y)
            expected=prod(pi)**2*prod(det(x) for x in (a,b,c,d))*(1-det(y)**2)
            assert signal(h,a,b,c,d)==expected
            assert det(y)==z**(r-1)
            tally['stationary_signal'] += 1

    # Negative pendant determinant: the signed gap reverses, but separation
    # and the risk denominator use its absolute value and square respectively.
    pi=[F(1,3),F(2,3)]
    a,b,c,d=[equal_input(pi,F(j,7)) for j in (1,2,3,5)]
    a=a[::-1]
    h=mm(diagonal(pi),equal_input(pi,F(3,4)))
    p=law(h,a,b,c,d)
    delta=signal(h,a,b,c,d)
    assert delta<0 and gaps(p,2)==(delta,delta)
    for t in (1,2):
        q=law(h,a,b,c,d,t)
        assert abs(delta)<=4*2*factorial(2)**2*l1(p,q)
    tally['negative_signal']+=1

    # An actual five-leaf tree: leaves 0,1 at the left node; leaf 2 at the
    # middle node; leaves 3,4 at the right node. Three hidden states are summed.
    r=2
    pi=[F(1,3),F(2,3)]
    a,b,c,d,e=[equal_input(pi,F(j,7)) for j in (1,2,3,4,5)]
    for z in (F(1,4),F(3,4),F(15,16)):
        y=equal_input(pi,z); zmat=equal_input(pi,F(2,3))
        full={x:sum((pi[u]*y[u][v]*zmat[v][w]*a[u][x[0]]*b[u][x[1]]*
                     c[v][x[2]]*d[w][x[3]]*e[w][x[4]]
                     for u,v,w in product(range(r),repeat=3)),F(0))
              for x in product(range(r),repeat=5)}
        marginal={x:F(0) for x in product(range(r),repeat=4)}
        for x,mass in full.items():marginal[x[:4]]+=mass
        truth=law(mm(diagonal(pi),y),a,b,c,mm(zmat,d))
        assert marginal==truth and sum(full.values())==1 and min(full.values())>0
        tally['five_leaf_marginals']+=1
        wrong={x:full[(x[0],x[2],x[1],x[3],x[4])] for x in full}
        wrong_marginal={x:F(0) for x in product(range(r),repeat=4)}
        for x,mass in wrong.items():wrong_marginal[x[:4]]+=mass
        assert gaps(wrong_marginal,r)[0]==0
        delta=gaps(truth,r)[0]
        assert delta>0
        assert l1(marginal,wrong_marginal)<=l1(full,wrong)
        assert delta<=4*r*factorial(r)**2*l1(full,wrong)
        tally['full_pattern_witnesses']+=1
    return {'status':'passed','checks':tally,'arithmetic':'exact rational','lean_compilation_performed':False}


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
