"""Enclose compressed split scores under the critical unit-rate process."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations


@dataclass(frozen=True)
class Ball:
    center: Q
    radius: Q = Q(0)

    def __add__(self, other):
        if isinstance(other, Ball):
            return Ball(self.center + other.center, self.radius + other.radius)
        return Ball(self.center + other, self.radius)

    __radd__ = __add__

    def __mul__(self, factor):
        assert isinstance(factor, (int, Q))
        return Ball(self.center * factor, self.radius * abs(factor))

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other * (-1)

    def __truediv__(self, divisor):
        return self * (Q(1) / divisor)

    @property
    def lo(self):
        return self.center - self.radius

    @property
    def hi(self):
        return self.center + self.radius


@cache
def log_unit(y):
    """Bound log(y) for 1 <= y <= 2 by the odd-power expansion."""
    assert 1 <= y <= 2
    z = (y - 1)/(y + 1)
    if not z:
        return Ball(Q(0))
    # Outward rounding on a fixed grid. For z <= 1/3 each omitted
    # term is at most one ninth of the preceding term.
    grid = 10**210
    step = z*z
    low, high = (grid*step).__floor__(), (grid*step).__ceil__()
    a, b = (2*grid*z).__floor__(), (2*grid*z).__ceil__()
    lower = upper = 0
    for k in range(1, 481, 2):
        lower += a // k
        upper += (b+k-1) // k
        a = (a*low) // grid
        b = (b*high+grid-1) // grid
    upper += 2*b
    return Ball(Q(lower+upper, 2*grid), Q(upper-lower, 2*grid))


@cache
def neglog(y):
    assert 0 < y <= 1
    k = 0
    while y < 1:
        y *= 2
        k += 1
    return k*log_unit(Q(2)) - log_unit(y)


# Tables hold empty, pure A, pure B and mixed probabilities with the
# A flag, B flag and both flags. Only the mixed coordinates need intervals.
zero = Ball(Q(0))


def join(left, right):
    e, a, b, x, y, z = left
    f, c, d, u, v, w = right
    h = a*d + b*c
    return (e*f, (e+a)*(f+c)-e*f, (e+b)*(f+d)-e*f,
            x*(f+d)+u*(e+b)+h, y*(f+c)+v*(e+a)+h, z*f+w*e+h)


def edge(table, t):
    e, a, b, x, y, z = table

    def pgf(q):
        return 1 - (1-q)/(1+t*(1-q))

    def deriv(q):
        return 1/(1+t*(1-q))**2

    v = t/(1+t*(1-e))
    if a*b:
        la = neglog(1-a*v)
        lb = neglog(1-b*v)
        ia = v + (la/a-v)*((a-b)/a)
        ib = v + (lb/b-v)*((b-a)/b)
        both = Ball(v/(1-a*v)) if a == b else (la-lb)/(a-b)
        x, y, z = x+2*a*b*ia, y+2*a*b*ib, z+2*a*b*both
    return (pgf(e), pgf(e+a)-pgf(e), pgf(e+b)-pgf(e),
            x*deriv(e+b), y*deriv(e+a), z*deriv(e))


@cache
def visit(tree, a, b):
    t, *children = tree
    if len(children) == 1:
        label = children[0]
        init = (Q(0), Q(label in a), Q(label in b), zero, zero, zero)
    else:
        left, right = children
        init = join(visit(left, a, b), visit(right, a, b))
    return edge(init, Q(t))


def subsets(taxa):
    for k in range(len(taxa)+1):
        yield from map(frozenset, combinations(sorted(taxa), k))


def split_mass(tree, a, b):
    assert a.isdisjoint(b) and min(len(a), len(b)) >= 2
    result = zero
    for missing in subsets(a | b):
        _, _, _, x, y, z = visit(tree, a - missing, b - missing)
        result += (-1)**len(missing) * (x+y-z)
    assert result.hi >= 0 and result.lo <= 1
    return result


def cuts(sides, taxa):
    return {frozenset((s & taxa, taxa-s)) for s in sides
            if min(len(s & taxa), len(taxa-s)) >= 2}


def compare(tree, labels, common, truth, rival, complete):
    result = zero
    base = list(map(frozenset, common))
    for r in subsets(frozenset(labels)):
        if len(r) < 4 or (complete and len(r) != len(labels)):
            continue
        good = cuts(base + [frozenset(truth)], r)
        alt = cuts(base + [frozenset(rival)], r)
        assert len(good) == len(alt) == len(r)-3
        for pair in alt-good:
            result += split_mass(tree, *pair)
        for pair in good-alt:
            result -= split_mass(tree, *pair)
    return result


def quartet(p, L, eta, length_c):
    assert isinstance(p, Q) and 0 < p < 1
    return (0, (1, 'g'), (L, (1/p-1, 'a'), (eta, (1/p-1, 'b'), (length_c, 'c'))))


def clock(L, T, eta):
    return (0, (L+T, 'g'), (L, (T, 'a'),
                              (eta, (T-eta, 'b'),
                               (eta, (T-2*eta, 'c'), (T-2*eta, 'd')))))


def clock_scores(L, T, eta):
    assert 0 < 2*eta < T
    tree = clock(L, T, eta)
    return tuple(compare(tree, 'gabcd', ['cd'], 'bcd', 'ab', complete)
                 for complete in (False, True))


@cache
def hit(pair):
    tree, a, b = pair
    return split_mass(tree, a, b)


def profile(tree, labels, complete):
    """Expected informative scores for every binary quartet or five-leaf tree."""
    taxa = frozenset(labels)
    pairs = [frozenset(p) for p in combinations(sorted(taxa), 2)]
    candidates = [(a, b) for a, b in combinations(pairs, 2) if a.isdisjoint(b)]
    result = {}
    for a, b in candidates:
        key = (''.join(sorted(a)), ''.join(sorted(b)))
        val = zero
        for r in subsets(taxa):
            if len(r) < 4 or (complete and r != taxa):
                continue
            for split in cuts([a, b], r):
                u, v = sorted(split, key=lambda q: sorted(q))
                val += hit((tree, u, v))
        result[key] = val
    return result


def certify(tree, labels, complete, winner, margin):
    scores = profile(tree, labels, complete)
    best = scores.pop(winner)
    gap = best.lo - max(other.hi for other in scores.values())
    assert gap > margin
    print(winner, "complete" if complete else "unrestricted", "margin >", margin)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    reversal = clock(4, 20, Q(1, 10))
    certify(reversal, "abcdg", False, ("ag", "cd"), Q(6, 10**6))
    certify(reversal, "abcdg", True, ("ab", "cd"), Q(1, 10**6))
    clock_tree = clock(10, 100, Q(1, 10**4))
    certify(clock_tree, "abcdg", False, ("ab", "cd"), Q(2, 10**8))
    certify(clock_tree, "abcdg", True, ("ab", "cd"), Q(9, 10**10))
    short = quartet(Q(1, 20), 4, Q(1, 100), 1)
    certify(short, "abcg", True, ("ab", "cg"), Q(5, 10**5))
    offclock = quartet(Q(1, 10**4), 4, Q(1, 10**12), 1)
    assert compare(offclock, "gabc", [], "bc", "ab", True).lo > Q(1, 4*10**9)
    c = 10**4
    for gap in clock_scores(c**5, c**6, Q(1, c**20)):
        assert gap.lo > Q(1, (1+c**5+c**6)*20*c**9)
