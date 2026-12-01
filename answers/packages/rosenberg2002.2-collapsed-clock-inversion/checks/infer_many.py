#!/usr/bin/env python3
"""Exact inversion for the (2,1,q) chronological collapsed-tree design.

Only Python's standard library is needed. All model membership decisions and
parameter bounds use Fraction arithmetic, square-free Sturm sequences, and
exact sign determination at isolated algebraic roots. No floating point enters
the decision. This program is independently checked, not formally refined.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json


def trim(p):
    p = list(map(Q, p))
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def add(p, q):
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def scale(p, a):
    return trim([a * c for c in p])


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    if not p or not q:
        return ()
    ans = [Q()] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            ans[i + j] += a * b
    return trim(ans)


def power(p, n):
    ans = (Q(1),)
    for _ in range(n):
        ans = mul(ans, p)
    return ans


def evaluate(p, x):
    ans = Q()
    for c in reversed(p):
        ans = ans * x + c
    return ans


def derivative(p):
    return trim([i * p[i] for i in range(1, len(p))])


def divide(p, q):
    if not q:
        raise ZeroDivisionError("zero polynomial")
    rem = list(p)
    quotient = [Q()] * max(0, len(p) - len(q) + 1)
    while rem and len(rem) >= len(q):
        k = len(rem) - len(q)
        c = rem[-1] / q[-1]
        quotient[k] = c
        for j, a in enumerate(q):
            rem[k + j] -= c * a
        rem = list(trim(rem))
    return trim(quotient), tuple(rem)


def monic(p):
    return scale(p, 1 / p[-1]) if p else ()


def gcd(p, q):
    while q:
        p, q = q, divide(p, q)[1]
    return monic(p)


def square_free(p):
    if len(p) < 2:
        return monic(p)
    return monic(divide(p, gcd(p, derivative(p)))[0])


def sturm(p):
    p = square_free(p)
    if not p:
        return ()
    seq = [p]
    if len(p) > 1:
        seq.append(derivative(p))
    while len(seq[-1]) > 1:
        rem = divide(seq[-2], seq[-1])[1]
        if not rem:
            break
        seq.append(scale(rem, -1))
    return tuple(seq)


def sign(x):
    return (x > 0) - (x < 0)


def variations(seq, x):
    signs = [sign(evaluate(p, x)) for p in seq]
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def root_count(seq, left, right):
    """Distinct roots in (left,right], including a root at the right endpoint."""
    return variations(seq, left) - variations(seq, right)


@dataclass
class Root:
    polynomial: tuple
    sequence: tuple
    left: Q
    right: Q

    def refine(self):
        if self.left == self.right:
            return
        mid = (self.left + self.right) / 2
        if evaluate(self.polynomial, mid) == 0:
            self.left = self.right = mid
        elif root_count(self.sequence, self.left, mid):
            self.right = mid
        else:
            self.left = mid

    def sign_at(self, p):
        p = trim(p)
        if not p:
            return 0
        if self.left == self.right:
            return sign(evaluate(p, self.left))
        common = gcd(self.polynomial, p)
        if len(common) > 1 and root_count(sturm(common), self.left, self.right):
            return 0
        seq = sturm(p)
        while True:
            value = evaluate(p, self.right)
            if value and not root_count(seq, self.left, self.right):
                return sign(value)
            self.refine()
            if self.left == self.right:
                return sign(evaluate(p, self.left))


def isolate(p, left=Q(), right=Q(1)):
    p = square_free(p)
    seq = sturm(p)
    todo = [(left, right)]
    roots = []
    while todo:
        l, r = todo.pop()
        n = root_count(seq, l, r)
        if n == 0:
            continue
        if n == 1:
            if evaluate(p, r) == 0:
                l = r
            roots.append(Root(p, seq, l, r))
            continue
        mid = (l + r) / 2
        todo.extend([(mid, r), (l, mid)])
    return sorted(roots, key=lambda root: root.right)


def interval_mul(p, q):
    vals = [a * b for a in p for b in q]
    return min(vals), max(vals)


def interval_evaluate(p, interval):
    ans = (Q(), Q())
    for c in reversed(p):
        lo, hi = interval_mul(ans, interval)
        ans = lo + c, hi + c
    return ans


def coefficients(q):
    if not isinstance(q, int) or q < 1:
        raise ValueError("q must be a positive integer")
    return Q(q - 1, q + 1), Q((q - 1) * (q - 2), (q + 1) * (q + 2))


def model_polynomials(q, d, bc):
    a, b = coefficients(q)
    z = (Q(), Q(1))
    f = (Q(1, 3), a / 6)
    h = trim((Q(1, 6), 3 * a / 20, Q(), b / 60))
    g = trim((Q(1, 18), a / 30, Q(), -b / 180))
    n = sub(add(scale(h, bc), scale(mul(mul(z, h), f), Q(1, 2))), scale(g, d))
    p = sub(mul(z, power(n, 2)), scale(mul(h, power(f, 2)), d))
    upper = sub(mul(z, h), (d,))
    lower = sub((d,), mul(power(z, 3), h))
    return f, h, n, p, upper, lower


def law(q, x, y):
    a, b = coefficients(q)
    z = x * y
    f = Q(1, 3) + a * z / 6
    h = Q(1, 6) + 3 * a * z / 20 + b * z**3 / 60
    g = Q(1, 18) + a * z / 30 - b * z**3 / 180
    d = z * y * y * h
    bc = (y - z / 2) * f + z * y * y * g
    return 1 - 2 * bc - d, bc + d, bc


def invert(q, ac, bc, bits=48):
    a, b = coefficients(q)
    ac, bc = Q(ac), Q(bc)
    d = ac - bc
    fail = {"status": "outside_model_image", "allocation": [2, 1, q]}
    if d <= 0 or d > Q(1, 6) + 3 * a / 20 + b / 60:
        return fail
    f, h, n, p, upper, lower = model_polynomials(q, d, bc)
    candidates = []
    for root in isolate(p):
        signs = [root.sign_at(t) for t in (n, upper, lower)]
        if signs[0] > 0 and min(signs[1:]) >= 0:
            candidates.append((root, signs))
    if not candidates:
        return fail
    assert len(candidates) == 1, "The proved injectivity theorem requires uniqueness."
    root, signs = candidates[0]
    tolerance = Q(1, 2**bits)
    denominator = mul(h, f)
    while True:
        zbox = root.left, root.right
        nl, nr = interval_evaluate(n, zbox)
        dl, dr = interval_evaluate(denominator, zbox)
        if nl > 0 and dl > 0:
            ybox = max(Q(), nl / dr), min(Q(1), nr / dl)
            if ybox[0] > 0:
                xbox = max(Q(), root.left / ybox[1]), min(Q(1), root.right / ybox[0])
                if max(ybox[1] - ybox[0], xbox[1] - xbox[0]) <= tolerance:
                    break
        root.refine()
    return {"status": "identified", "allocation": [2, 1, q],
            "x_interval": list(map(str, xbox)), "y_interval": list(map(str, ybox)),
            "z_interval": list(map(str, zbox)), "interval_width_at_most": str(tolerance),
            "polynomial_degree": len(p) - 1,
            "polynomial_coefficients_ascending": list(map(str, p)),
            "certificate_signs_N_H_K": signs,
            "arithmetic": "exact Fraction and Sturm isolation",
            "formal_program_refinement": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("ab", type=Q)
    parser.add_argument("ac", type=Q)
    parser.add_argument("bc", type=Q)
    parser.add_argument("--bits", type=int, default=48)
    parser.add_argument("--duplicated-sister", choices=["A", "B"], default="A")
    args = parser.parse_args()
    if min(args.ab, args.ac, args.bc) < 0 or args.ab + args.ac + args.bc <= 0:
        parser.error("counts must be nonnegative and have positive total")
    if args.q < 1 or args.bits < 0:
        parser.error("q must be positive and bits nonnegative")
    total = args.ab + args.ac + args.bc
    ac, bc = args.ac / total, args.bc / total
    if args.duplicated_sister == "B":
        ac, bc = bc, ac
    result = invert(args.q, ac, bc, args.bits)
    if args.duplicated_sister == "B":
        result["allocation"] = [1, 2, args.q]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
