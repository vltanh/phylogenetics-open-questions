"""Outward rounded intervals for third-position moment fits on a calibrated tree."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
from prepare import BASES, PATTERNS

S = 10**18


def box(a, b):
    assert a <= b
    return I(F((a*S)//1, S), F(-((-b*S)//1), S))


def point(v):
    return v if isinstance(v, I) else I(F(v), F(v))


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __add__(self, x):
        x = point(x)
        return box(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-point(x))

    def __rsub__(self, x):
        return point(x) + (-self)

    def __mul__(self, x):
        x = point(x)
        p = [a*b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = point(x)
        assert x.lo > 0 or x.hi < 0
        return self * box(1 / x.hi, 1 / x.lo)

    def __rtruediv__(self, x):
        return point(x) / self

    def root(self):
        assert self.lo >= 0
        return I(F(isqrt(self.lo*S*S//1), S), F(isqrt(self.hi*S*S//1)+1, S))

    def log(self):
        assert 0 < self.lo <= self.hi < 1
        y = (1-self)/(1+self)
        assert 0 < y.lo <= y.hi < 1
        p = y
        s = point(0)
        for j in range(20):
            s += p / (2*j + 1)
            p = p*y*y
        remainder = p / (41*(1-y*y))
        return -2 * (s + I(F(0), remainder.hi))

    def show(self):
        a = round(self.lo * 10**6)
        assert a == round(self.hi * 10**6)
        return f"{a//10**6}.{a%10**6:06}"


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def statistics(counts):
    assert len(counts) == 64 and all(type(n) is int and n >= 0 for n in counts)
    n = sum(counts)
    def frequency(test):
        return F(sum(c for c, p in zip(counts, PATTERNS) if test(p)), n)
    leaves = [[frequency(lambda p: p[i] == b) for b in BASES] for i in range(3)]
    agree = [frequency(lambda p: p[i-1] == p[i-2]) for i in range(3)]
    return leaves, agree


def fit(counts, outgroup="mean"):
    (H, R, M), (rm, hm, hr) = statistics(counts)
    pooled = [(x+y+z)/3 for x, y, z in zip(H, R, M)]
    p2 = dot(pooled, pooled)
    stationary = 80 * point((rm-p2)/(1-p2)).log() / point(((hm+hr)/2-p2)/(1-p2)).log()
    if outgroup != "mean":
        assert outgroup in ("HM", "HR")
        raw = hm if outgroup == "HM" else hr
        stationary = 80 * point((rm-p2)/(1-p2)).log() / point((raw-p2)/(1-p2)).log()
    A = {"mean": (hm-dot(H, M) + hr-dot(H, R))/2, "HM": hm-dot(H, M),
         "HR": hr-dot(H, R)}[outgroup]
    B = rm-dot(R, M)
    assert 0 < A < B
    k = point(A / B).root()
    def ceiling(h, r, m):
        a = h/k
        return I(min(a.lo, r, m), min(a.hi, r, m))
    caps = sorted([ceiling(*v) for v in zip(H, R, M)], key=lambda v: v.lo)
    m, a, b, c = caps
    assert 0 < m.lo and m.hi <= min(a.lo, b.lo, c.lo)
    t = ((m*m + 2*B/3).root()-m)/2
    rest = a+b+c
    z = (B/2-a*b-b*c-a*c)/rest
    small = m+3*t
    large = rest+z
    assert 0 < z.lo and z.hi <= m.lo and m.hi <= t.lo
    assert rest.hi <= small.lo < small.hi < large.lo and large.hi < 1
    assert large.hi <= (m+3*a).lo
    def date(r):
        return 80 * r.log()/(k*r).log()
    return stationary, date(large), date(small)


def jackknife(counts):
    n = sum(counts)
    rows = []
    for i, multiplicity in enumerate(counts):
        if not multiplicity:
            continue
        c = list(counts)
        c[i] -= 1
        f, l, u = fit(c)
        rows.append((multiplicity, [f, l, u, l-f, u-f]))
    def error(i):
        mean = sum(nj*r[i] for nj, r in rows) / n
        variance = sum(nj * (r[i]-mean) * (r[i]-mean) for nj, r in rows) * F(n-1, n)
        return variance.root()
    return [error(i) for i in range(5)]


def main():
    for gene, data in json.loads(Path(__file__).with_name("counts.json").read_text()).items():
        for label, counts in data["alignments"].items():
            f, l, u = fit(counts)
            print(gene, label, sum(counts), *(x.show() for x in (f, l, u, l-f, u-f)))
            if label == "H8":
                print("jackknife", *(x.show() for x in jackknife(counts)))
                for pair in ("HM", "HR"):
                    print(pair, *(x.show() for x in fit(counts, pair)))


if __name__ == "__main__":
    main()
