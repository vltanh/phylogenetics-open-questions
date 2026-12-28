#!/usr/bin/env python3
"""Compute the exact rooted-triple and unrooted quintet substitution statistics.

The input lists ordinary edges and independent-inheritance cycles in backward
time order. Use rational strings for exact arithmetic.
"""

import argparse
from fractions import Fraction as Q
import json


def coordinates(g, x, y):
    h = 1-g
    return g*g*x+h*h*y+2*g*h, g**3*x**3+h**3*y**3+3*g*g*h*x+3*g*h*h*y


def kernel(a, b):
    matrix = [[Q(0) for _ in range(7)] for _ in range(7)]
    matrix[0][0] = b
    for i in range(1, 4):
        matrix[0][i] = (a-b)/2
        matrix[0][i+3] = (2-3*a+b)/6
        matrix[i][i] = a
        matrix[i][i+3] = 1-a
        matrix[i+3][i+3] = Q(1)
    return matrix


def cycle_summary(g, x, y):
    h = 1-g
    d = g**4*x**6+h**4*y**6+4*g**3*h*x**3+4*g*h**3*y**3+6*g**2*h**2*x*y
    offset = (4*g**2*h**2*(1-x)*(1-y)
              - Q(2, 3)*g**3*h*(1-x)**2*(x+2)
              - Q(2, 3)*g*h**3*(1-y)**2*(y+2))
    return (*coordinates(g, x, y), d, offset)


def combine(left, right):
    a, b, d, v = left
    x, y, z, c = right
    return a*x, b*y, d*z, v+d*c


def summary(records):
    accumulated = (Q(1), Q(1), Q(1), Q(0))
    for record in records:
        if set(record) == {"edge"}:
            x = Q(str(record["edge"]))
            if not 0 < x < 1:
                raise ValueError("Edge survival must lie strictly between 0 and 1")
            part = (x, x**3, x**6, Q(0))
        elif set(record) == {"g", "x", "y"}:
            g, x, y = (Q(str(record[z])) for z in ("g", "x", "y"))
            if not all(0 < v < 1 for v in (g, x, y)):
                raise ValueError("Cycle parameters must lie strictly between 0 and 1")
            part = cycle_summary(g, x, y)
        else:
            raise ValueError("Expected exactly edge or g/x/y")
        accumulated = combine(accumulated, part)
    return accumulated


def graft_observations(s):
    a, b, d, v = s
    def middle(z):
        return Q(19, 96)+(v-Q(2, 15)*d*z**6)/1024
    return (a/48, 107*b/327680, middle(Q(1, 2)), middle(Q(1, 4)))


def recover(observations):
    """Recover the response coordinates in the known six-leaf graft."""
    p, q, r, s = observations
    d = 1024*(s-r)/(Q(2, 15)*(Q(1, 2)**6-Q(1, 4)**6))
    v = 1024*(r-Q(19, 96))+Q(2, 15)*d*Q(1, 2)**6
    return 48*p, Q(327680, 107)*q, d, v


def compress(records):
    a, b, d, v = summary(records)
    S = 4*a-2
    disc = 32*b-S**3-12*S
    feasible = 0 < S < 2 and 0 <= disc < 3*S**3 and disc < 3*S*(2-S)**2
    inverse = {"g": "1/2", "S": str(S), "D": str(disc), "radicand": str(disc/(3*S)),
               "x": "(S+sqrt(radicand))/2", "y": "(S-sqrt(radicand))/2"} if feasible else None
    return {
        "A": str(a), "B": str(b), "D": str(d), "offset": str(v),
        "half_inheritance_cycle_certificate": inverse,
        "edge_equivalent": b == a**3,
        "edge_survival": str(a) if b == a**3 else None,
        "quintet_edge_equivalent": b == a**3 and d == a**6 and v == 0,
        "graft_observations": [str(z) for z in graft_observations((a, b, d, v))],
        "kernel": [[str(z) for z in row] for row in kernel(a, b)],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    args = parser.parse_args()
    with open(args.input) as f:
        print(json.dumps(compress(json.load(f)), indent=2))
