"""Simultaneous quartet screens from square tables of paired counts."""
import argparse
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path


def radius(n, comparisons, delta):
    """Round a one-sided family radius up in integer count units."""
    if n <= 0 or comparisons <= 0 or not 0 < delta < 1:
        raise ValueError("positive sizes and an error probability in (0,1) required")
    k = 0
    while delta * (1 << k) < comparisons:
        k += 1
    return F(1 + isqrt((n * k - 1) // 2), n)


def summary(table):
    if (not isinstance(table, list) or len(table) != 3
            or any(not isinstance(row, list) or len(row) != 3 for row in table)
            or any(type(c) is not int or c < 0 for row in table for c in row)):
        raise ValueError("expected a 3 by 3 table of nonnegative integer counts")
    n = sum(map(sum, table))
    if n == 0:
        raise ValueError("empty sample")
    q, d = [], []
    for i, row in enumerate(table):
        q.append(F(sum(row) + sum(col[i] for col in table), 2 * n))
        d.append(q[-1] - F(row[i], n))
    return n, q, d


def fits(lo, hi, i, b):
    j, h = (i + 1) % 3, (i + 2) % 3
    return (max(0, (1 - hi[i]) / 2, lo[j], lo[h])
            <= min(b, (1 - lo[i]) / 2, hi[j], hi[h]))


def screen(table, comparisons, delta):
    n, q, d = summary(table)
    r = radius(n, comparisons, delta)
    lo = [max(F(0), a - 2 * z - 3 * r / 2) for a, z in zip(q, d)]
    hi = [min(F(1), a + 3 * z + 2 * r) for a, z in zip(q, d)]
    cap = []
    for a, z in zip(q, d):
        L, U = a - r, z + r
        cap.append(3 * U / (L + 3 * U) if 2 * U <= L else F(2, 3))
    total = [max(F(0), (sum(d) - r) / 2), min(F(2, 3), sum(d) + r)]
    ok = (all(a <= b for a, b in zip(lo, hi)) and sum(lo) <= 1 <= sum(hi)
          and sum(d) - r <= F(2, 3))
    out = dict(n=n, radius=r, q=q, d=d, cf_lower=lo, cf_upper=hi,
               row_caps=cap, overall_error=total, inconsistent=not ok)
    if ok:
        out.update(star=all(a <= F(1, 3) <= b for a, b in zip(lo, hi)),
                   tree=[i for i in range(3) if fits(lo, hi, i, F(1, 3))],
                   cut=[i for i in range(3) if fits(lo, hi, i, F(1, 2))])
    return out


def family(tables, delta):
    delta = F(delta)
    if not isinstance(tables, dict) or not tables:
        raise ValueError("expected a nonempty mapping of quartet labels to paired counts")
    return {key: screen(table, 14 * len(tables), delta) for key, table in tables.items()}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path, help="JSON object keyed by prespecified quartet labels")
    ap.add_argument("--delta", default="1/20", help="family error probability as a fraction")
    args = ap.parse_args()
    print(json.dumps(family(json.loads(args.input.read_text()), args.delta),
                     default=str, indent=2))
