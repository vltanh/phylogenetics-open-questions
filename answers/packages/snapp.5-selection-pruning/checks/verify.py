#!/usr/bin/env python3
"""Synthetic exact checks for the Bernstein transforms and lost-mass identity."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from selection_pruning import Edge, coalesce, convolve_degrees, exp_neg_lower, integrate, multiply, mutate, select


def b(n, r, x):
    return comb(n,r)*x**r*(1-x)**(n-r)


def evaluate(c, x):
    n = len(c)-1
    return sum(y*b(n,r,x) for r,y in enumerate(c))


def draws(n, x):
    for ordered in product((0,1), repeat=n):
        k = sum(ordered)
        yield ordered, x**k * (1-x)**(n-k)


bound = exp_neg_lower(2)
assert isinstance(bound, F)
assert bound == exp_neg_lower(F(2))

checks = 0
for n in range(1,6):
    c = [F((j+3)**2 % 13, 13) for j in range(n+1)]
    for x in (F(0),F(1,5),F(2,3),F(1)):
        for bit in (0,1):
            brute = sum(w*c[sum(bits)+bit] for bits,w in draws(n-1,x))
            assert evaluate(mutate(c,bit),x) == brute
            checks += 1
        for k in range(2,n+1):
            brute = sum(w*c[sum(bits)+(k-1)*bits[0]] for bits,w in draws(n-k+1,x))
            assert evaluate(coalesce(c,k),x) == brute
            checks += 1
        for rule in ((F(0),F(1),F(1)),(F(0),F(0),F(1)),(F(0),F(3,8),F(1,7),F(1))):
            m = len(rule)-1
            expected = sum(
                w*((1-rule[sum(bits[:m])])*c[sum(bits[m:])]
                   + rule[sum(bits[:m])]*c[sum(bits[m:])+1])
                for bits,w in draws(n+m-1,x)
            )
            assert evaluate(select(c,rule),x) == expected
            checks += 1


def leaf(n, red):
    return {n:[F(r==red) for r in range(n+1)]}


for cap in (3,4,5):
    edges = [Edge(cap,F(t,20), (F(1,9),F(1,7)),
                  ((F(0),F(1,3)),(F(2,5),F(2,7))),
                  ((F(1,4),tuple(map(F,rule))),))
             for t,rule in ((4,(0,1,1)),(7,(0,0,1)),(3,(0,F(1,2),0,1)),(6,(0,1,1)))]
    degree = [edge.propagate({n:F(1)},steps=10,degree_only=True)
              for edge,n in zip(edges[:3],(1,1,1),strict=True)]
    degree_subtree = convolve_degrees(degree[0],degree[1],cap)
    degree_subtree = edges[3].propagate(degree_subtree,steps=10,degree_only=True)
    retained = sum(convolve_degrees(degree_subtree,degree[2],cap).values())
    all_labels = []
    for counts in product((0,1),repeat=3):
        candidates = [edge.propagate(leaf(1,count),steps=10)
                      for edge,count in zip(edges[:3],counts,strict=True)]
        subtree = multiply(candidates[0],candidates[1],cap)
        subtree = edges[3].propagate(subtree,steps=10)
        root = multiply(subtree,candidates[2],cap)
        all_labels.append(root)
    for x in (F(0),F(1,3),F(5,6),F(1)):
        root_moment = lambda n, j: b(n,j,x)
        assert 0 < retained < 1
        assert sum(integrate(message,root_moment) for message in all_labels) == retained
        checks += 1

print(f'PASS: {checks} exact map or missing-mass comparisons, including a three-leaf tree.')
