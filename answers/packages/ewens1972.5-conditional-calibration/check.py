"""Exact probabilities for a phased sample with a random bottleneck."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path

TYPES = list(product(range(2), repeat=2))
MAXIMUM = F(180471, 607483)


def child(parents, u, r):
    """Choose a first parent, a potential donor, a switch and mutations."""
    p = Counter()
    m = len(parents)
    for a, b in product(parents, repeat=2):
        for switch, i, j in product(range(2), repeat=3):
            weight = (r if switch else 1-r) * u**(i+j) * (1-u)**(2-i-j)
            p[a ^ i, (b if switch else a) ^ j] += weight / m**2
    assert sum(p.values()) == 1
    return p


def ordered(m, u, r):
    mass = Counter()
    for parents in product(range(2), repeat=m):
        p = child(parents, u, r)
        for row in product(TYPES, repeat=4):
            counts = tuple(sorted(Counter(row).values()))
            mass[counts] += prod(p[k] for k in row) / 2**m
    assert sum(mass.values()) == 1
    return mass[2, 2], mass[1, 3]


def pairs(m, u, r):
    even = skew = F(0)
    for i in range(m+1):
        f = F(i, m)
        w = F(comb(m, i), 2**m)
        z = u + f*(1-2*u)
        b = (1-r)*u*(1-u) + r*z*(1-z)
        for p, q in combinations([z-b, b, b, 1-z-b], 2):
            even += w * 6*p*p*q*q
            skew += w * 4*p*q*(p*p+q*q)
    return even, skew


def gap(m, x, y):
    w, r = (36+13*x)/64, (4-3*y)/8
    answer = F(0)
    for i in range(m+1):
        f = F(i, m)
        v = (2*f-1)**2*w
        z = (1+w*(1-4*r*f*(1-f)))/2
        t = 1-z
        s2 = (t*t+v+z*z)/2
        s3 = (t**3+z**3+3*v*z)/4
        s4 = (t**4+v*v+6*v*z*z+z**4)/8
        term = 180471*4*(s3-s4) - 427012*3*(s2*s2-s4)
        answer += F(comb(m, i), 2**m) * term
    return answer


def coefficients(values):
    """Convert values at i/4 to coefficients in the Bernstein basis."""
    matrix = [[F(comb(4, j) * i**j * (4-i)**(4-j), 4**4)
               for j in range(5)] + [values[i]] for i in range(5)]
    for i in range(5):
        pivot = [v / matrix[i][i] for v in matrix[i]]
        matrix = [pivot if k == i else [a-row[i]*b for a, b in zip(row, pivot)]
                  for k, row in enumerate(matrix)]
    return [row[-1] for row in matrix]


def certificate(m):
    grid = [[gap(m, F(i, 4), F(j, 4)) for j in range(5)] for i in range(5)]
    rows = [coefficients(row) for row in grid]
    table = list(zip(*(coefficients(col) for col in zip(*rows))))
    for i, row in enumerate(table):
        for j, z in enumerate(row):
            assert z >= 0 and (z == 0) == (m == 3 and i == j == 0)
    tex = Path(__file__).with_name("docs").joinpath("paper.tex").read_text(encoding="utf-8")
    minima = "&".join(str(int(min(row))) for row in table)
    assert f"m={m}&{minima}" in tex
    return table


def compute():
    cases = []
    for m, a, b in [(2, 8, 8), (3, 16, 8), (3, 8, 8), (3, 8, 2)]:
        u, r = F(1, a), F(1, b)
        h, l = ordered(m, u, r)
        assert (h, l) == pairs(m, u, r)
        assert gap(m, (64*(1-2*u)**2-36)/13, (4-8*r)/3) == 180471*(h+l)-607483*h
        cases.append(dict(m=m, u=u, r=r, event=h+l, balanced=h/(h+l)))
    t, v, w, z = (row["balanced"] for row in cases)
    assert t < F(3, 11) < v < w < z == MAXIMUM
    level = F(1, 20)
    power = level * F(3, 7) / MAXIMUM
    assert power > level
    return dict(cases=cases, bernstein={str(m): certificate(m) for m in (2, 3)},
                level=level, reject_on_balance=level/MAXIMUM, power=power,
                ewens_worst_size=level*MAXIMUM/F(3, 11))


if __name__ == "__main__":
    report = json.dumps(compute(), default=str, indent=2) + "\n"
    assert report == Path(__file__).with_name("results.json").read_text(encoding="utf-8")
    print("Ordered samples, conditional probabilities and polynomial certificates agree.")
