#!/usr/bin/env python3
"""Independent exact checks. Standard-library rational arithmetic; no floating optimizer."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PATTERNS = list(product((0, 1), repeat=4))
COUNTS = [5, 3, 3, 4, 3, 2, 2, 3, 3, 2, 2, 3, 4, 3, 3, 5]
PERMS = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b, q=F(1, 5)):
    """Arithmetic in Q[a] with a^2=q."""
    return a[0] * b[0] + q * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def trans(fidelity, parent, child):
    sign = 1 if parent == child else -1
    return (1 + sign * fidelity[0]) / 2, sign * fidelity[1] / 2


def enumerate_cfn(t, x, bits, q=F(1, 5)):
    bits = [bits[j] for j in PERMS[t]]
    answer = (F(0), F(0))
    for u, v in product((0, 1), repeat=2):
        term = mul((F(1, 2), F(0)), trans((x, F(0)), u, v), q)
        for parent, bit in zip((u, u, v, v), bits):
            term = mul(term, trans((F(0), F(1)), parent, bit), q)
        answer = add(answer, term)
    assert answer[1] == 0, "Odd pendant-fidelity term did not cancel"
    return answer[0]


def closed_probability(t, x, bits, q=F(1, 5)):
    b0, b1, b2, b3 = [bits[j] for j in PERMS[t]]
    A, B, C, D = (1 + q) ** 2, 4 * q, (1 - q) ** 2, 1 - q ** 2
    if b0 == b1 == b2 == b3:
        return (A + B * x) / 16
    if b0 == b1 and b2 == b3:
        return (A - B * x) / 16
    if sum(bits) == 2:
        return C / 16
    return D / 16


def integral(r, s, A=F(9), B=F(5)):
    """Integrate the expanded polynomial over [0,1], exactly."""
    return sum((F(comb(r, i) * comb(s, j), i + j + 1)
                * A ** (r + s - i - j) * B ** (i + j) * (-1) ** j
                for i in range(r + 1) for j in range(s + 1)), F(0))


def exact_peak(r, s, A=F(9), B=F(5)):
    mode = A * (r - s) / (B * (r + s))
    assert 0 < mode < 1
    # Positive factors imply the log derivative has the sign of this affine numerator.
    assert B * ((r - s) * A - B * (r + s) * mode) == 0
    return mode, (A + B * mode) ** r * (A - B * mode) ** s



def information(q):
    """Exact observed-pattern Fisher matrix, using the direction 1-x."""
    a = [F(9, 10), F(9, 10), F(3, 10), F(3, 10)]
    def edge(i, y, z):
        return a[i]*(y == z)+(1-a[i])/q
    J = [[F(0)]*7 for _ in range(7)]
    for y in product(range(q), repeat=4):
        def marginal(I, derivative=None):
            return sum(prod((int(z == y[i])-F(1,q) if i == derivative
                             else edge(i,y[i],z)) for i in I)
                       for z in range(q))/q
        p = marginal(range(4))
        assert p > 0
        d = [marginal(range(4), i) for i in range(4)]
        d += [marginal(t[:2])*marginal(t[2:])-p for t in PERMS]
        for i,j in product(range(7), repeat=2):
            J[i][j] += d[i]*d[j]/p
    def reduce(M):
        assert M[0][0] > 0
        return [[x-row[0]*M[0][j]/M[0][0] for j,x in enumerate(row) if j]
                for row in M[1:]]
    S = J
    for _ in range(4):
        S = reduce(S)
    reduce(reduce(reduce(S)))
    assert S[1][1] == S[2][2]
    return S, S[1][1]/S[0][0]

def main():
    data = json.loads((ROOT / "checks" / "star_boundary_exploration.json").read_text())
    S, r = information(2)
    assert [[str(x) for x in row] for row in S] == data["schur_fisher"]
    assert 9 < r < 16 and r == F(data["c0_c1_squared"])
    _, r = information(4)
    assert 9 < r < 16 and r == F(data["jc_c0_c1_squared"])

    assert sum(COUNTS) == 50 and min(COUNTS) > 0
    for q in (F(3, 17), F(1, 5), F(1, 2), F(9, 10)):
        for x in (F(0), F(1, 5), F(27, 35), F(1)):
            for t in range(3):
                probs = [enumerate_cfn(t, x, b, q) for b in PATTERNS]
                assert probs == [closed_probability(t, x, b, q) for b in PATTERNS]
                assert sum(probs) == 1 and min(probs) > 0
    assert [closed_probability(0, F(1, 5), b) for b in PATTERNS] == [F(n, 50) for n in COUNTS]
    x0, P0 = exact_peak(10, 8)
    x1, P1 = exact_peak(10, 4)
    assert (x0, x1) == (F(1, 5), F(27, 35))
    P0 *= 4 ** 8
    P1 *= 4 ** 12
    M0 = integral(10, 8) * 4 ** 8
    M1 = integral(10, 4) * 4 ** 12
    assert P0 == F(10995116277760000000000)
    assert P1 == F(982550754314370479554560000000000, 678223072849)
    assert M0 == F(341754296513233838738571264, 46189)
    assert M1 == F(3236057482560139593515008, 3003)
    assert P0 > P1 > 0 and M0 > M1 > 0
    profile, posterior = P0 / (P0 + 2 * P1), M0 / (M0 + 2 * M1)
    assert profile == F(86812553324672, 109689345779633)
    assert posterior == F(109509891155668802086029, 141408284919918224959117)
    assert profile - posterior > F(17, 1000)
    assert F(39, 40) ** 2 * P0 * M1 > F(41, 40) ** 2 * P1 * M0
    result = {"sites": 50, "profile": str(profile), "posterior": str(posterior),
              "profile_decimal": float(profile), "posterior_decimal": float(posterior),
              "gap_decimal": float(profile - posterior),
              "relative_error_obstruction": "1/40", "status": "exact arithmetic passed"}
    print(json.dumps(result, indent=2))
    subprocess.run([sys.executable, str(ROOT / "checks" / "verify_robust.py")], check=True)


if __name__ == "__main__":
    main()
