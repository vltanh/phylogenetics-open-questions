#!/usr/bin/env python3
"""Generate irredundant closed CFN star inequalities and exact certificates.

Subset and negative-sign patterns use the same integer mask order. Inputs are
lists of fractions. Membership requires all odd Fourier coordinates to vanish.
Enumeration takes space proportional to the stored intermediate families.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
from math import gcd
import json
from pathlib import Path


def parity(mask):
    return -1 if mask.bit_count() % 2 else 1


def dot(row, vector):
    return sum(c * x for c, x in zip(row, vector, strict=True) if c)


def transform(table):
    """Walsh transform in negative-sign mask order."""
    z = list(map(Q, table))
    if not z or len(z) & (len(z) - 1):
        raise ValueError("table length must be a positive power of two")
    step = 1
    while step < len(z):
        for i in range(len(z)):
            if not i & step:
                j = i | step
                z[i], z[j] = z[i] + z[j], z[i] - z[j]
        step *= 2
    return z


def upper(x, inverse=False):
    """Sum over supersets, or apply the inverse signed sum."""
    z = list(x)
    step = 1
    while step < len(z):
        for i in range(len(z)):
            if not i & step:
                z[i] += (-1 if inverse else 1) * z[i | step]
        step *= 2
    return z


def column(size, a):
    return tuple(parity(a ^ s) if s & a == s else 0 for s in range(size))


def primitive(row):
    factor = gcd(*row)
    return tuple(x // factor for x in row)


def support(row):
    return sum(1 << s for s, weight in enumerate(row) if weight)


def join(rows, g):
    """Intersect one odd-coordinate equation by the support adjacency test."""
    plus, minus, keep = [], [], []
    touches = [0] * len(g)
    for i, row in enumerate(rows):
        h = dot(row, g)
        mask = support(row)
        for s, weight in enumerate(row):
            if weight:
                touches[s] |= 1 << i
        if h > 0:
            plus.append((mask, row, h))
        elif h < 0:
            minus.append((mask, row, -h))
        else:
            keep.append(row)
    if not plus or not minus:
        return tuple(keep)

    # In each block a lookup maps the allowed support to the set of rows
    # contained in it on that block. Intersecting blocks tests the full union.
    block = 6
    width = (1 << block) - 1
    everyone = (1 << len(rows)) - 1
    lookups = []
    for offset in range(0, len(g), block):
        masks = [everyone]
        for touching in touches[offset:offset + block]:
            masks = [old & ~touching for old in masks] + masks
        lookups.append((offset, masks))

    for a, p, x in plus:
        for b, q, y in minus:
            allowed = a | b
            contained = everyone
            for offset, masks in lookups:
                contained &= masks[(allowed >> offset) & width]
            if contained.bit_count() == 2:
                keep.append(primitive(tuple(y * u + x * v for u, v in zip(p, q, strict=True))))
    return tuple(keep)


def coefficients(row):
    """Return the primitive normal on the even coordinates."""
    return primitive(tuple(dot(row, column(len(row), a)) if parity(a) == 1 else 0
                           for a in range(len(row))))


class Star:
    def __init__(self, n, order=None):
        if n < 0:
            raise ValueError("negative leaf count")
        self.size = 1 << n
        indices = range(self.size)
        odd = [a for a in indices if parity(a) < 0]
        order = sorted(odd, key=int.bit_count) if order is None else list(order)
        if sorted(order) != odd:
            raise ValueError("order must list each odd subset exactly once")
        self.layers = []
        rows = tuple(tuple(int(i == j) for i in indices) for j in indices)
        for a in order:
            g = column(self.size, a)
            self.layers.append((g, rows))
            rows = join(rows, g)
        self.rows = rows

    def facets(self):
        return sorted(map(coefficients, self.rows))

    def positive_facets(self):
        """Normals for positive laws with the Fourier equalities supplied."""
        if self.size < 8:
            raise ValueError("positive facets require at least three leaves")
        # Fix the first sign and skip the constant pattern.
        automatic = {tuple(parity(z & a) if parity(a) > 0 else 0
                           for a in range(self.size))
                     for z in range(2, self.size, 2)}
        return [c for c in self.facets() if c not in automatic]

    def positive_tests(self):
        """Minimal list for positive unit-mass laws, including symmetry tests."""
        tests = self.positive_facets()
        masks = range(self.size)
        odd = [a for a in masks if parity(a) < 0]
        tests.extend(tuple(int(i == a) for i in masks) for a in odd)
        tests.append(tuple(-int(parity(a) < 0) for a in masks))
        return tests

    def test(self, profile):
        """Return exact signed slack and normal, or nonnegative endpoint weights."""
        q = list(map(Q, profile))
        if len(q) != self.size:
            raise ValueError("expected the full Fourier vector in mask order")
        if q[0] != 1:
            return dict(member=False, failed_equality="unit mass", residual=str(q[0] - 1))
        for a, value in enumerate(q):
            if parity(a) < 0 and value:
                return dict(member=False, failed_equality="odd coordinate",
                            mask=a, residual=str(value))
        x = upper(q, inverse=True)
        for row in self.rows:
            if dot(row, x) < 0:
                c = coefficients(row)
                return dict(member=False, normal=c, residual=str(dot(c, q)))
        for g, rows in reversed(self.layers):
            lower, upper_limits = [], []
            for row in rows:
                a, value = dot(row, g), dot(row, x)
                if a > 0:
                    lower.append(-value / a)
                elif a < 0:
                    upper_limits.append(-value / a)
                else:
                    assert value >= 0
            t = max(lower) if lower else min(upper_limits, default=Q(0))
            assert all(t <= bound for bound in upper_limits)
            x = [w + t * a for w, a in zip(x, g, strict=True)]
        assert min(x) >= 0 and sum(x) == 1
        assert [v if parity(a) > 0 else 0 for a, v in enumerate(upper(x))] == q
        return dict(member=True, weights={a: str(w) for a, w in enumerate(x) if w})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--facets", action="store_true")
    group.add_argument("--positive-facets", action="store_true",
                       help="minimal list for positive symmetric laws (n >= 3)")
    group.add_argument("--positive-tests", action="store_true",
                       help="minimal list for all positive probability laws (n >= 3)")
    group.add_argument("--table", type=Path, help="JSON array of site probabilities")
    group.add_argument("--profile", type=Path, help="JSON array of Fourier coordinates")
    args = parser.parse_args()
    if (args.positive_facets or args.positive_tests) and args.n < 3:
        parser.error("positive-input lists require at least three leaves")
    model = Star(args.n)
    if args.facets:
        result = model.facets()
    elif args.positive_facets:
        result = model.positive_facets()
    elif args.positive_tests:
        result = model.positive_tests()
    elif args.table or args.profile:
        data = json.loads((args.table or args.profile).read_text(), parse_float=Q)
        result = model.test(transform(data) if args.table else data)
    else:
        result = {"leaves": args.n, "rows": len(model.rows)}
    print(json.dumps(result))


if __name__ == "__main__":
    main()
