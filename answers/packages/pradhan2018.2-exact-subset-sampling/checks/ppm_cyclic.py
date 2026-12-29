#!/usr/bin/env python3
"""Exact fixed-root PPM counting with equal profiles and cyclic ancestry graphs.

The algorithm counts all locally admissible parent maps on each active subset,
then removes cyclic components by root-component deconvolution. Arithmetic is
exact. This is exponential software, not a practical-scale performance claim.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from random import Random

from ppm_sampler import Instance, rational, submasks


def _mul(p, q, degree):
    return [sum(p[j] * q[k-j] for j in range(k+1))
            for k in range(degree+1)]


def count_tables(factors):
    """Return (tree count, A, B, trees), using O(n^3 3^n) ring operations.

    Parent 0 is the distinguished root. Nonroot vertex v has bit v-1.
    factors[v][C] is a Boolean test on the exact child set C. A[S] uses only
    parents in S; B[S] uses S plus the root. Inactive parents impose no tests.
    A and B include cyclic maps; only the deconvolved tree count excludes them.
    """
    if not factors:
        raise ValueError('At least the root factor is required')
    n = len(factors)-1
    size = 1 << n
    if any(len(row) != size or any(x not in (0, 1) for x in row)
           for row in factors):
        raise ValueError('Each factor must be a Boolean table of length 2^n')
    zeta = []
    for row in factors:
        z = [[0] * (n+1) for _ in range(size)]
        for mask, allowed in enumerate(row):
            z[mask][mask.bit_count()] = allowed
        for bit in range(n):
            for mask in range(size):
                if mask & (1 << bit):
                    z[mask] = [x+y for x, y in
                               zip(z[mask], z[mask ^ (1 << bit)])]
        zeta.append(z)
    A, B, trees = ([0] * size for _ in range(3))
    # Every proper subset has a smaller integer mask, so its tree count exists.
    for S in range(size):
        degree = S.bit_count()
        for R in submasks(S):
            poly = [1] + [0] * degree
            for v in range(1, n+1):
                if S & (1 << (v-1)):
                    poly = _mul(poly, zeta[v][R], degree)
            sign = -1 if (degree-R.bit_count()) & 1 else 1
            A[S] += sign * poly[degree]
            B[S] += sign * _mul(poly, zeta[0][R], degree)[degree]
        trees[S] = B[S] - sum(trees[T] * A[S ^ T]
                              for T in submasks(S) if T != S)
        assert A[S] >= 0 and B[S] >= 0 and trees[S] >= 0
    assert A[0] == 1
    return trees[-1], A, B, trees


def require_parent(factors, child, parent):
    """Restrict an existing factor table, preserving every earlier restriction."""
    if child == 0:
        raise ValueError('The root has no parent')
    bit = 1 << (child-1)
    return [[allowed if bool(mask & bit) == (v == parent) else 0
             for mask, allowed in enumerate(row)]
            for v, row in enumerate(factors)]


class GeneralInstance:
    """Frequency rows are mutations; root is an explicit observed row index.

    Identical and zero profiles are accepted. Public edges and returned parent
    maps use original row indices. Counting fixes this root; if several roots
    are allowed, sum the separate fixed-root counts.
    """
    def __init__(self, frequencies, root=0):
        f = tuple(tuple(rational(x) for x in row) for row in frequencies)
        if not f or not f[0] or any(len(row) != len(f[0]) for row in f):
            raise ValueError('A nonempty rectangular frequency matrix is required')
        if any(x < 0 or x > 1 for row in f for x in row):
            raise ValueError('Frequencies must lie in [0,1]')
        if root not in range(len(f)):
            raise ValueError('Root must be an observed row index')
        if not all(all(x >= y for x, y in zip(f[root], row)) for row in f):
            raise ValueError('The chosen root does not dominate all mutations')
        self.root = root
        self.order = (root,) + tuple(v for v in range(len(f)) if v != root)
        self.inverse = {v: i for i, v in enumerate(self.order)}
        self.f = tuple(f[v] for v in self.order)
        self.N, self.n, self.m = len(f), len(f)-1, len(f[0])
        self.full = (1 << self.n)-1
        sums = [[Fraction(0)] * self.m for _ in range(1 << self.n)]
        for mask in range(1, 1 << self.n):
            bit = mask & -mask
            child = bit.bit_length()
            sums[mask] = [sums[mask ^ bit][s] + self.f[child][s]
                          for s in range(self.m)]
        self.base = []
        for v in range(self.N):
            self.base.append([
                int((v == 0 or not (mask & (1 << (v-1)))) and
                    all(sums[mask][s] <= self.f[v][s] for s in range(self.m)))
                for mask in range(1 << self.n)])

    # Reuse only the exact local-restriction builder, not DAG counting/sampling.
    factors = Instance.factors

    def count(self, factors=None):
        return count_tables(self.base if factors is None else factors)[0]

    def sample(self, rng=None, factors=None):
        """Uniform integer-ticket self-reduction, O(n^5 3^n) operations."""
        rng = Random() if rng is None else rng
        current = self.base if factors is None else factors
        total = self.count(current)
        if total == 0:
            raise ValueError('The instance has no feasible trees')
        parents = {}
        for child in range(1, self.N):
            choices = [v for v in range(self.N) if v != child]
            weights = [self.count(require_parent(current, child, parent))
                       for parent in choices]
            assert sum(weights) == total
            ticket = rng.randrange(total)
            for parent, weight in zip(choices, weights):
                if ticket < weight:
                    parents[self.order[child]] = self.order[parent]
                    current = require_parent(current, child, parent)
                    total = weight
                    break
                ticket -= weight
        assert total == 1 and self.validate(parents, factors)
        return parents

    def edge_marginals(self, factors=None):
        a = self.base if factors is None else factors
        total = self.count(a)
        if total == 0:
            raise ValueError('The instance has no feasible trees')
        return {(self.order[parent], self.order[child]):
                Fraction(self.count(require_parent(a, child, parent)), total)
                for child in range(1, self.N)
                for parent in range(self.N) if parent != child}

    def validate(self, parents, factors=None):
        if set(parents) != set(self.order[1:]):
            return False
        masks = [0] * self.N
        for child, parent in parents.items():
            if parent not in self.inverse:
                return False
            masks[self.inverse[parent]] |= 1 << (self.inverse[child]-1)
        a = self.base if factors is None else factors
        if not all(a[v][masks[v]] for v in range(self.N)):
            return False
        for child in parents:
            v = child
            for _ in range(self.n):
                if v == self.root:
                    break
                v = parents[v]
            if v != self.root:
                return False
        return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON frequency rows and optional fixed root (default 0)')
    ap.add_argument('--samples', type=int, default=1)
    ap.add_argument('--seed', type=int, default=0)
    args = ap.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    instance = GeneralInstance(data['frequencies'], data.get('root', 0))
    count = instance.count()
    rng = Random(args.seed)
    samples = [instance.sample(rng) for _ in range(args.samples)] if count else []
    print(json.dumps({'count': count, 'root': instance.root, 'samples': samples},
                     sort_keys=True))


if __name__ == '__main__':
    main()
