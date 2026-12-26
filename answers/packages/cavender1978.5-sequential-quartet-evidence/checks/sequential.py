"""Exact rational sequential evidence for iid CFN site pairs.

An arithmetic operation uses unbounded integers: O(1) updates does not mean
O(1) bit complexity. The binary alignment must be supplied by the caller;
this program does not infer homology, impute data, or recode DNA.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as F
from itertools import combinations
import json
import sys


def admissible(e):
    ep, em, ez = e
    return min(e) >= 0 and ez <= 1 and ep + em + 6 * ez <= 8 and em + ez <= 2


def projected_factors(plus: int, minus: int, zero: int):
    """Past-data factors; empirical laws are projected before using the oracle."""
    if min(plus, minus, zero) < 0:
        raise ValueError("Counts must be nonnegative")
    n = plus + minus + zero + 3
    p, m = F(plus + 1, n), F(minus + 1, n)
    if p <= m:
        return (F(1), F(1), F(1))
    scale = min(F(1), F(1, 2) / (p + 3 * m))
    p, m = scale * p, scale * m
    rho = p + m
    if rho <= F(1, 4):
        result = (2 * p / rho, 2 * m / rho, F(1))
    else:
        result = (8 * p, 8 * m, F(4, 3) * (1 - rho))
    if not admissible(result):
        raise ArithmeticError("Internal factor feasibility failure")
    return result


@dataclass
class Evidence:
    plus: int = 0
    minus: int = 0
    zero: int = 0
    adaptive: F = F(1)
    # A=sum_{j=0}^P binom(P+M+1,j), B=binom(P+M+1,P).
    binomial_sum: int = 1
    binomial_term: int = 1
    peak: F = F(1)

    @property
    def sign_mixture(self):
        return F(self.binomial_sum, (self.minus + 1) * self.binomial_term)

    @property
    def value(self):
        return (self.adaptive + self.sign_mixture) / 2

    def update(self, z: int):
        if z not in (-1, 0, 1):
            raise ValueError("The contrast must be -1, 0, or 1")
        f = projected_factors(self.plus, self.minus, self.zero)
        self.adaptive *= f[{1: 0, -1: 1, 0: 2}[z]]
        k = self.plus + self.minus
        a, b = self.binomial_sum, self.binomial_term
        if z == 1:
            next_coefficient, rem = divmod(b * (self.minus + 1), self.plus + 1)
            if rem:
                raise ArithmeticError("Nonintegral Pascal update")
            self.binomial_sum = 2 * a + next_coefficient
            self.binomial_term, rem = divmod(b * (k + 2), self.plus + 1)
            if rem:
                raise ArithmeticError("Nonintegral binomial update")
            self.plus += 1
        elif z == -1:
            self.binomial_sum = 2 * a - b
            self.binomial_term, rem = divmod(b * (k + 2), self.minus + 2)
            if rem:
                raise ArithmeticError("Nonintegral binomial update")
            self.minus += 1
        else:
            self.zero += 1
        self.peak = max(self.peak, self.value)
        return self.value


def quartet_scores(x, y):
    """Three twice-symmetrized split products, for binary columns."""
    if len(x) != 4 or len(y) != 4 or any(v not in (0, 1) for v in (*x, *y)):
        raise ValueError("Each quartet column must contain four binary states")
    x, y = tuple(1 - 2 * v for v in x), tuple(1 - 2 * v for v in y)
    scores = []
    for a, b, c, d in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
        scores.append(x[a] * x[b] * y[c] * y[d] + x[c] * x[d] * y[a] * y[b])
    return scores


@dataclass
class QuartetStream:
    alpha: F = F(1, 20)
    tested_quartets: int = 1
    evidence: dict = field(default_factory=lambda: {
        (i, j): Evidence() for i in range(3) for j in range(3) if i != j
    })

    def __post_init__(self):
        if not 0 < self.alpha < 1 or self.tested_quartets < 1:
            raise ValueError("Need 0 < alpha < 1 and a fixed positive quartet count")

    @property
    def threshold(self):
        return 2 * self.tested_quartets / self.alpha

    def update(self, x, y):
        s = quartet_scores(x, y)
        for (i, j), e in self.evidence.items():
            numerator = s[i] - s[j]
            if numerator not in (-4, 0, 4):
                raise ArithmeticError("Contrast is outside the proven alphabet")
            e.update(numerator // 4)
        return self.certified()

    def certified(self):
        return tuple(i for i in range(3) if all(
            self.evidence[(i, j)].peak >= self.threshold for j in range(3) if j != i
        ))

    def confidence_set(self):
        cert = self.certified()
        if not cert:
            return (0, 1, 2)
        if len(cert) == 1:
            return cert
        return ()  # Conflicting certificates are exposed, never silently resolved.


def run_alignment(rows, alpha=F(1, 20)):
    """All quartets of a fixed binary alignment, processed in consecutive pairs.

    Returns implicit topology constraints. It does not enumerate compatible
    global trees. An unpaired final site is retained but supplies no evidence.
    """
    if len(rows) < 4 or len(set(map(len, rows))) != 1:
        raise ValueError("At least four equal-length binary rows are required")
    if any(c not in "01" for row in rows for c in row):
        raise ValueError("Only unambiguous binary characters 0 and 1 are supported")
    quartets = list(combinations(range(len(rows)), 4))
    streams = {q: QuartetStream(alpha, len(quartets)) for q in quartets}
    for k in range(0, len(rows[0]) - 1, 2):
        for q, stream in streams.items():
            stream.update([int(rows[i][k]) for i in q], [int(rows[i][k + 1]) for i in q])
    return {','.join(map(str, q)): list(s.confidence_set()) for q, s in streams.items()}


if __name__ == "__main__":
    # stdin: {"rows": ["001...", ...], "alpha": "1/20"}
    request = json.load(sys.stdin)
    result = run_alignment(request["rows"], F(request.get("alpha", "1/20")))
    print(json.dumps({"split_order": ["12|34", "13|24", "14|23"],
                      "quartet_confidence_sets": result}, indent=2))
