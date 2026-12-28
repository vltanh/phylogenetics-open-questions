"""Level-two symmetry distribution and certified constants, using only the standard library."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
import re
import tarfile
from math import comb, factorial
from itertools import permutations

# Theorem 7.1 of Bouvel, Gambette & Mansouri: H(y) = P(y)/(4(1-y)^6).
P = [0, 0, 36, -102, 159, -148, 81, -24, 3]


def head_count(d):
    return factorial(d) * sum(c * comb(d - j + 5, 5)
                              for j, c in enumerate(P) if j <= d) // 4


def poly_add(result, poly, scalar=1, shift=0):
    for i, a in enumerate(poly):
        result[i + shift] += a * scalar


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        poly_add(out, b, x, i)
    return out


def distribution(nmax):
    # ordered[d,n] counts ordered lists of d nonempty decorated subnetworks
    # partitioning [n], by the sum of their local symmetry exponents.
    ordered = {(0, 0): [1], (1, 1): [1]}
    answers = {1: [1]}
    for n in range(2, nmax + 1):
        total = [0] * n
        for d in range(2, n + 1):
            children = [0] * (n - d + 1)
            for i in range(1, n - d + 2):
                poly_add(children, multiply(answers[i], ordered[d - 1, n - i]), comb(n, i))
            ordered[d, n] = children
            unordered = []
            for coefficient in children:
                q, rem = divmod(coefficient, factorial(d))
                assert rem == 0
                unordered.append(q)
            # The only positive local exponent is 1, for one two-port head.
            poly_add(total, unordered, head_count(d) - int(d == 2))
            if d == 2:
                poly_add(total, unordered, shift=1)
        ordered[1, n] = answers[n] = total
    return answers


def deriv(poly):
    return [i * c for i, c in enumerate(poly)][1:]


def evaluate(poly, x):
    value = 0
    for c in reversed(poly):
        value = value * x + c
    return value


def head(x, rigid=False):
    """Head series and its first two derivatives at an exact rational argument."""
    p, dp, ddp = (evaluate(poly, x) for poly in (P, deriv(P), deriv(deriv(P))))
    t = 1 - x
    h = p / (4 * t**6)
    dh = (dp * t + 6 * p) / (4 * t**7)
    ddh = (ddp * t**2 + 12 * dp * t + 42 * p) / (4 * t**8)
    if rigid:
        return h - x*x/2, dh - x, ddh - 1
    return h, dh, ddh


class Interval:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        points = [x*y for x in [self.lo, self.hi] for y in [other.lo, other.hi]]
        return Interval(min(points), max(points))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Interval(1/other.hi, 1/other.lo)

    def decimal(self, digits=10):
        scale = 10**digits
        lo = self.lo * scale
        hi = self.hi * scale
        lower, upper = lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)
        return f"[{lower // scale}.{lower % scale:0{digits}d}, {upper // scale}.{upper % scale:0{digits}d}]"


def critical(rigid=False):
    # H' and H'' are increasing by the original nonnegative head coefficients.
    lo, hi = F(0), F(1, 2)
    for _ in range(80):
        mid = (lo + hi)/2
        if head(mid, rigid)[1] < 1:
            lo = mid
        else:
            hi = mid
    assert head(lo, rigid)[1] < 1 <= head(hi, rigid)[1]
    tau = Interval(lo, hi)
    rho = tau - Interval(head(lo, rigid)[0], head(hi, rigid)[0])
    return tau, rho, Interval(head(lo, rigid)[2], head(hi, rigid)[2])


def cross_group():
    arcs = {(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 6)}
    out = []
    for interior in permutations(range(1, 5)):
        p = (0,) + interior + (5, 6)
        if {(p[u], p[v]) for u, v in arcs} == arcs:
            out.append(p)
    assert len(out) == 2 and out[1] == (0, 2, 1, 3, 4, 5, 6)


def source_heads(path):
    """Enumerate the label-preserving maps on the authors' 18 two-leaf DOT graphs."""
    with tarfile.open(path) as archive:
        item = archive.extractfile("SmallNetworksFirstCases/L-rootedLevel2.dot.txt")
        assert item is not None
        source = item.read().decode("utf8")
    tables = defaultdict(set)
    for tag, a, b in re.findall(r'"L(\d+)_([^"]+)" -> "L\1_([^"]+)"', source):
        tables[int(tag)].add((a, b))
    assert set(tables) == set(range(1, 19))
    signatures = set()
    orders = {}
    for tag, edges in sorted(tables.items()):
        vertices = {x for pair in edges for x in pair}
        free = sorted(vertices - {"u", "1", "2"})
        codes = Counter()
        for image in permutations(range(3, 3 + len(free))):
            perm = dict(zip(free, image))
            perm.update({"u": 0, "1": 1, "2": 2})
            codes[tuple(sorted((perm[a], perm[b]) for a, b in edges))] += 1
        code = min(codes)
        assert code not in signatures
        signatures.add(code)
        orders[tag] = codes[code]
    assert Counter(orders.values()) == {1: 17, 2: 1}
    print("Published DOT graphs: 18 distinct two-port heads; sole symmetric head:",
          next(tag for tag, size in orders.items() if size == 2))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source-archive", type=Path, help="arXiv:1909.10460v3 source .tar.gz")
    args = parser.parse_args()
    if args.source_archive:
        source_heads(args.source_archive)
    cross_group()
    answers = distribution(20)
    # BGM Theorem 7.1, first six coefficients converted to labelled counts.
    assert [sum(answers[n]) for n in range(1, 7)] == [
        1, 18, 1143, 120078, 17643570, 3332111850]
    assert answers[2] == [17, 1]
    for n in (2, 3, 4, 5, 6, 10, 15, 20):
        counts = answers[n]
        assert len(counts) == n and all(x > 0 for x in counts)
        assert counts[-1] == factorial(2*n - 2) // (2**(n-1) * factorial(n-1))
        prob = 1 - F(counts[0], sum(counts))
        print(f"n={n:2d}, rigid={counts[0]}, total={sum(counts)}, Pr(symmetry)={float(prob):.7f}")
    tau, rho, ddh = critical()
    tau0, rho0, _ = critical(True)
    lam = tau*tau/(Interval(2)*rho)
    var = lam + lam*lam - tau*tau/(rho*ddh)
    for name, val in [('tau', tau), ('rho', rho), ('tau_rigid', tau0), ('rho_rigid', rho0),
                      ('rigidity_base', rho/rho0), ('mean_slope', lam), ('variance_slope', var)]:
        print(name, val.decimal())


if __name__ == "__main__":
    main()
