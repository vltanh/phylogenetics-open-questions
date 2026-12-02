"""Outward rational interval checks of the unrestricted quartet witness."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations, product


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    @staticmethod
    def point(x):
        return x if isinstance(x, Interval) else Interval(F(x), F(x))

    def __add__(self, y):
        y = self.point(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-self.point(y))

    def __rsub__(self, y):
        return self.point(y) - self

    def __mul__(self, y):
        y = self.point(y)
        bounds = [a * b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(bounds), max(bounds))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = self.point(y)
        if y.lo <= 0 <= y.hi:
            raise ValueError("denominator interval contains zero")
        return self * Interval(1 / y.hi, 1 / y.lo)

    def square(self):
        bounds = [self.lo ** 2, self.hi ** 2]
        return Interval(F(0) if self.lo <= 0 <= self.hi else min(bounds), max(bounds))

    def decimal(self):
        return tuple(round(float(x), 9) for x in (self.lo, self.hi))


PAIRS = list(product((-1, 1), repeat=2))
SPLIT_A = (0, 1, 2, 3)
SPLIT_B = (0, 2, 1, 3)
LEFT = F("0.3873014828")
RIGHT = F("0.3873014830")


def class_key(split, u, v, w):
    i, j, k, l = split
    state = [0] * 4
    state[i], state[j], state[k], state[l] = 1, u, w, v * w
    return tuple(s * state[0] for s in state[1:])


def witness(theta):
    a, b, c, d, h = map(F, ("0.9", "0.9", "0.4", "0.8", "0.4"))
    r, q = a * b, c * d
    out = {}
    for u, v in PAIRS:
        cond = h * (a + u * b) / (1 + u * r) * (c + v * d) / (1 + v * q)
        for w in (-1, 1):
            out[class_key(SPLIT_A, u, v, w)] = (1 + u * r + v * q + u * v * theta) * (1 + w * cond) / 8
    return out


def pair_marginals(empirical, split):
    table = {(u,v): (empirical[class_key(split,u,v,-1)], empirical[class_key(split,u,v,1)])
             for u,v in PAIRS}
    marginals = {uv: p + q for uv, (p,q) in table.items()}
    cond = {uv: (q - p) / (p + q) for uv, (p,q) in table.items()}
    return marginals, cond


def rank_one_residual(theta, split):
    _, cond = pair_marginals(witness(theta), split)
    return cond[-1,-1] * cond[1,1] - cond[-1,1] * cond[1,-1]


def log_unit_interval(x, terms=20):
    """Log on [1,2], using a positive atanh series and a geometric remainder."""
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * z ** (2*terms + 1) / (2*terms + 1) / (1 - z*z)
    return Interval(lo, lo + tail)


LOG2 = log_unit_interval(F(2))


def log_point(x):
    if x <= 0:
        raise ValueError("log argument must be positive")
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x >= 2:
        x /= 2
        exponent += 1
    return log_unit_interval(x) + exponent * LOG2


def log_interval(x):
    return Interval(log_point(x.lo).lo, log_point(x.hi).hi)


def det(matrix):
    total = 0
    for p in permutations(range(3)):
        sign = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))
        total += sign * matrix[0][p[0]] * matrix[1][p[1]] * matrix[2][p[2]]
    return total


def certify_fit(empirical, split):
    marginal, cond = pair_marginals(empirical, split)
    r = sum(u * marginal[u,v] for u,v in PAIRS)
    q = sum(v * marginal[u,v] for u,v in PAIRS)
    d = sum(u * v * marginal[u,v] for u,v in PAIRS)
    z = cond[1,1]
    assert min(r.lo, q.lo, z.lo) > 0
    x, y = cond[-1,1] / z, cond[1,-1] / z
    a = (1+r).square() - x.square() * (1-r).square()
    b = (1+q).square() - y.square() * (1-q).square()
    for ratio, prod, denom in ((x,r,a),(y,q,b)):
        for sign in (-1,1):
            e = 1 + prod + sign * (1-prod)*ratio
            assert e.lo > 0
            sq = prod * e.square() / denom
            assert 0 < sq.lo <= sq.hi < 1
    internal_sq = z.square() * a * b / (16*r*q)
    assert 0 < internal_sq.lo <= internal_sq.hi < 1

    # At a rank-one root the model reproduces every conditional mean.
    expected_log_likelihood = 0
    for u,v in PAIRS:
        for w in (-1,1):
            fitted = (1+u*r) * (1+v*q) * (1+w*cond[u,v]) / 8
            expected_log_likelihood += empirical[class_key(split,u,v,w)] * log_interval(fitted)

    jac_cond = {(1,1): (0,0,1), (-1,1): (z,0,x),
                (1,-1): (0,z,y), (-1,-1): (z*y,z*x,x*y)}
    gram = [[sum(marginal[uv] * jac_cond[uv][i] * jac_cond[uv][j] /
                  (1-cond[uv].square()) for uv in PAIRS)
             for j in range(3)] for i in range(3)]
    var_product = (1-r.square()) * (1-q.square())
    jac = (4*r*a/(1-r.square())) * (4*q*b/(1-q.square())) * (2*z)
    info_det = det(gram) * jac.square() / var_product
    opg_factor = 1 - (d-r*q).square() / var_product
    opg_det = opg_factor * info_det
    sandwich_det = opg_factor / info_det
    return expected_log_likelihood, info_det, opg_det, sandwich_det


def main():
    lo, hi = (rank_one_residual(theta, SPLIT_B) for theta in (LEFT, RIGHT))
    assert lo * hi < 0
    data = witness(Interval(LEFT, RIGHT))
    assert min(interval.lo for interval in data.values()) > 0
    first = certify_fit(data, SPLIT_A)
    second = certify_fit(data, SPLIT_B)
    assert first[0].lo > F("-1.5985") > F("-1.6386") > second[0].hi
    assert first[1].lo > F("1.6381") > F("1.1062") > second[1].hi
    assert first[2].lo > F("1.54") > F("0.97") > second[2].hi
    assert first[3].hi < F("0.59") < F("0.77") < second[3].lo
    print("Exact endpoint residual signs:", "positive" if lo > 0 else "negative",
          "positive" if hi > 0 else "negative")
    print("Log likelihood, information det, score-product det, sandwich det")
    print("12|34", [x.decimal() for x in first])
    print("13|24", [x.decimal() for x in second])


if __name__ == "__main__":
    main()
