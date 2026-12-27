"""Exact quartet risks and a finite search over binary edit prices."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import json


def distance(a, b, mismatch=1, gap=1):
    row = [gap * j for j in range(len(b) + 1)]
    for x in a:
        out = [row[0] + gap]
        for j, y in enumerate(b):
            out.append(min(row[j] + mismatch * (x != y), row[j+1] + gap, out[-1] + gap))
        row = out
    return row[-1]


def site_weights():
    # Direct summation over the signs at the ends of the internal edge.
    table = []
    for bits in range(16):
        a, b, c, d = [(-1 if bits >> i & 1 else 1) * r
                      for i, r in enumerate((2, 4, 6, 7))]
        row = []
        for w, x, y, z in ((a,b,c,d), (a,c,b,d), (a,d,b,c)):
            mass = sum((8 + 6*s*t) * (8+w*s) * (8+x*s) * (8+y*t) * (8+z*t)
                       for s, t in product((-1, 1), repeat=2))
            assert mass > 0
            row.append(mass)
        table.append(row)
    unit = gcd(*(v for row in table for v in row))
    assert all(sum(row[i] for row in table) == 64 * 8**5 for i in range(3))
    assert all(table[j] == table[j ^ 15] for j in range(16))
    return [[v // unit for v in row] for row in table], 64 * 8**5 // unit


def regimes(n):
    # All relevant cost lines are m * x + 2 * j.
    ends = sorted({Q(0), Q(2)} | {Q(2*j, m) for m in range(1, n+1)
                                   for j in range(1, m+1)})
    words = [tuple((i >> k) & 1 for k in range(n)) for i in range(2**n)]
    tables = {}
    for l, r in zip(ends, ends[1:]):
        for ratio, name in (((l+r)/2, f"({l},{r})"), (r, str(r))):
            classes = {}
            matrix = tuple(tuple(classes.setdefault(
                distance(a, b, ratio.numerator, ratio.denominator), len(classes))
                                 for b in words) for a in words)
            assert all(matrix[i][j] == matrix[i ^ (2**n-1)][j ^ (2**n-1)]
                       for i, j in product(range(2**n), repeat=2))
            tables.setdefault(matrix, []).append(name)
    return tables


def totals(n):
    table, scale = site_weights()
    matrices = regimes(n)
    scores = [(m, defaultdict(lambda: [0, 0, 0])) for m in matrices]
    hamming = defaultdict(lambda: [0, 0, 0])
    full = 0
    for b, c, d in product(range(2**n), repeat=3):
        # Fix a zero first sequence, then vary the common orientation at every site.
        columns = [((b >> k & 1) << 1) | ((c >> k & 1) << 2) | ((d >> k & 1) << 3)
                   for k in range(n)]
        weights = [prod(table[j][i] for j in columns) for i in range(3)]
        u, v, w = weights
        full += max(weights)
        h = tuple(x.bit_count() for x in (b,c,d,b^c,b^d,c^d))
        row = hamming[h]
        row[0] += u
        row[1] += v
        row[2] += w
        for a in range(2**(n-1)):
            x, y, z = a ^ b, a ^ c, a ^ d
            for mat, result in scores:
                entry = result[mat[a][x],mat[a][y],mat[a][z],mat[x][y],mat[x][z],mat[y][z]]
                entry[0] += u
                entry[1] += v
                entry[2] += w
    denominator = 3 * scale**n
    def accuracy(data, mult):
        assert all(mult * sum(row[i] for row in data.values()) == scale**n
                   for i in range(3))
        return Q(mult * sum(map(max, data.values())), denominator)
    upper = Q(full * 2**n, denominator)
    ordinary = accuracy(hamming, 2**n)
    result = {"full": str(upper), "Hamming": str(ordinary), "edit": []}
    assert ordinary < upper
    for mat, data in scores:
        acc = accuracy(data, 2)
        assert acc <= upper
        result["edit"].append({"costs": matrices[mat], "accuracy": str(acc)})
    return result


def profile_check(n):
    """Group ordered alignments by unoriented sign counts using the factored site law."""
    from itertools import combinations_with_replacement
    from math import factorial
    groups = defaultdict(lambda: [0, 0, 0])
    full = 0
    for profile in combinations_with_replacement(range(8), n):
        count = factorial(n) * 2**n // prod(factorial(profile.count(j)) for j in range(8))
        def mass(j, split):
            a, b, c, d = [Q(q, 8) * (-1)**(j >> k & 1)
                          for k, q in enumerate((2, 4, 6, 7))]
            p, q, r, s = ((a,b,c,d), (a,c,b,d), (a,d,b,c))[split]
            return ((1+p*q)*(1+r*s)+Q(3,4)*(p+q)*(r+s))/16
        scores = [count * prod(mass(j,i) for j in profile) for i in range(3)]
        full += max(scores)
        h = tuple(sum(((j >> a) ^ (j >> b)) & 1 for j in profile)
                  for a, b in combinations(range(4), 2))
        for i in range(3):
            groups[h][i] += scores[i]
    assert sum(map(sum, groups.values())) == 3
    return full / 3, sum(map(max, groups.values())) / 3


def quartet():
    from math import exp
    def jc(d):
        return (3/4) * (1-exp(-4*d/3))
    opposite = (2*jc(0.9), jc(1.8)+jc(0.4), 2*jc(1.1))
    assert tuple(round(v, 4) for v in opposite) == (1.0482, 0.9920, 1.1540)
    table, scale = site_weights()
    assert scale == 4096
    for columns, expected in [
        ((0, 12, 10, 6, 12), (247410763227, 229949252217, 253665439875)),
        ((14, 2, 4, 8, 12), (302964062427, 264927255417, 289100671875)),
    ]:
        assert tuple(prod(table[j][i] for j in columns) for i in range(3)) == expected


def verify():
    leaves = ("ACAAAG", "ACGGAG", "UAAGGG", "UAAGAC")
    assert [distance(x,y) for x,y in combinations(leaves,2)] == [2,4,4,3,4,2]
    assert sum(x != y for x,y in zip(*leaves[1:3])) == 4
    quartet()
    result = totals(5)
    full, ordinary = profile_check(5)
    assert (full, ordinary) == (Q(result["full"]), Q(result["Hamming"]))
    optimum = max(Q(x["accuracy"]) for x in result["edit"])
    assert optimum == ordinary
    assert [name for x in result["edit"] if Q(x["accuracy"]) == optimum
            for name in x["costs"]] == ["(0,2/5)", "2/5", "(2/5,1/2)"]
    return result


if __name__ == "__main__":
    result = verify()
    assert result == json.loads(Path(__file__).with_name("results.json").read_text())
    print("Exact quartet risks and edit price classes agree.")
