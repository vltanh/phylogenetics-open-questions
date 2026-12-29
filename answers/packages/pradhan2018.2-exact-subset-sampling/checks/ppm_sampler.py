#!/usr/bin/env python3
"""Exact DAG perfect-phylogeny mixture counting and sampling.

Rows of frequencies are mutations, columns are samples. Values must be exact
rationals (integers, Fraction, or decimal/fraction strings). Floats are rejected.
The root is an observed mutation; no synthetic normal clone is inserted.
"""
from __future__ import annotations
from fractions import Fraction
from random import Random
from typing import Mapping, Iterable
import argparse
import json


def submasks(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            break
        s = (s - 1) & mask


def rational(x):
    if isinstance(x, float):
        raise TypeError('Use exact strings or Fractions, not binary floats')
    return Fraction(x)


class Instance:
    """Distinct-profile ancestry DAG with a fixed observed root.

    Internally the vertices are topologically ordered, root first. Public
    parent maps and restrictions use original input row indices.
    """
    def __init__(self, frequencies, root=None):
        f = tuple(tuple(rational(x) for x in row) for row in frequencies)
        if not f or not f[0] or any(len(row) != len(f[0]) for row in f):
            raise ValueError('A nonempty rectangular frequency matrix is required')
        if any(x < 0 or x > 1 for row in f for x in row):
            raise ValueError('Frequencies must lie in [0,1]')
        if len(set(f)) != len(f):
            raise ValueError('Equal frequency profiles are outside the DAG scope')
        dominates = lambda a, b: all(x >= y for x, y in zip(f[a], f[b]))
        roots = [i for i in range(len(f)) if all(dominates(i, j) for j in range(len(f)))]
        if root is None:
            if len(roots) != 1:
                raise ValueError('No unique dominating observed root exists')
            root = roots[0]
        if root not in roots:
            raise ValueError('The chosen root does not dominate all mutations')
        self.order = tuple(sorted(range(len(f)), key=lambda i: (-sum(f[i]), i)))
        assert self.order[0] == root
        self.inverse = {v: i for i, v in enumerate(self.order)}
        self.f = tuple(f[i] for i in self.order)
        self.N = len(f)
        self.n = self.N - 1
        self.m = len(f[0])
        self.root = root
        self.full = (1 << self.n) - 1
        self.out = []
        for v in range(self.N):
            self.out.append(sum(1 << (w-1) for w in range(v+1, self.N)
                                if all(x >= y for x, y in zip(self.f[v], self.f[w]))))
        sums = [[Fraction(0)] * self.m for _ in range(1 << self.n)]
        for mask in range(1, 1 << self.n):
            bit = mask & -mask
            w = bit.bit_length()
            sums[mask] = [sums[mask ^ bit][s] + self.f[w][s] for s in range(self.m)]
        self.base = []
        for v in range(self.N):
            row = [0] * (1 << self.n)
            for mask in submasks(self.out[v]):
                row[mask] = int(all(sums[mask][s] <= self.f[v][s] for s in range(self.m)))
            self.base.append(row)

    def factors(self, forced: Mapping[int, int] | None = None,
                forbidden: Iterable[tuple[int, int]] = (),
                child_sets: Mapping[int, Iterable[Iterable[int]]] | None = None):
        """Local factors, optionally requiring/forbidding edges parent->child.

        forced maps child to parent. child_sets maps parent to its permitted
        exact sets of children; this supports arbitrary local side constraints.
        """
        a = [row[:] for row in self.base]
        for child, parent in (forced or {}).items():
            if child == self.root:
                raise ValueError('The root has no parent')
            c, p = self.inverse[child], self.inverse[parent]
            bit = 1 << (c - 1)
            for v in range(self.N):
                for mask in range(1 << self.n):
                    if bool(mask & bit) != (v == p):
                        a[v][mask] = 0
        for parent, child in forbidden:
            if child == self.root:
                continue
            p, c = self.inverse[parent], self.inverse[child]
            bit = 1 << (c - 1)
            for mask in range(1 << self.n):
                if mask & bit:
                    a[p][mask] = 0
        for parent, sets in (child_sets or {}).items():
            p = self.inverse[parent]
            valid = set()
            for children in sets:
                children = set(children)
                if self.root in children:
                    continue
                valid.add(sum(1 << (self.inverse[c]-1) for c in children))
            for mask in range(1 << self.n):
                if mask not in valid:
                    a[p][mask] = 0
        return a

    def count_fast(self, factors=None):
        """Ranked zeta/Mobius formula: O(N*n^2*2^n) ring operations."""
        a = self.base if factors is None else factors
        size = 1 << self.n
        product = [[1] + [0] * self.n for _ in range(size)]
        for row in a:
            z = [[0] * (self.n + 1) for _ in range(size)]
            for mask in range(size):
                z[mask][mask.bit_count()] = row[mask]
            for bit in range(self.n):
                b = 1 << bit
                for mask in range(size):
                    if mask & b:
                        for k in range(self.n + 1):
                            z[mask][k] += z[mask ^ b][k]
            for mask in range(size):
                old = product[mask]
                product[mask] = [sum(old[j] * z[mask][k-j] for j in range(k+1))
                                 for k in range(self.n+1)]
        answer = sum((-1 if (self.n-mask.bit_count()) & 1 else 1) * product[mask][self.n]
                     for mask in range(size))
        assert answer >= 0
        return answer

    def suffix_table(self, factors=None):
        """O(N*3^n) operations; N*2^n counts retained for repeated sampling."""
        a = self.base if factors is None else factors
        size = 1 << self.n
        dp = [[0] * size for _ in range(self.N + 1)]
        dp[self.N][0] = 1
        for v in range(self.N-1, -1, -1):
            for mask in range(size):
                dp[v][mask] = sum(a[v][c] * dp[v+1][mask ^ c] for c in submasks(mask))
        return dp

    def sample_suffix(self, rng=None, factors=None, table=None):
        a = self.base if factors is None else factors
        dp = self.suffix_table(a) if table is None else table
        rng = Random() if rng is None else rng
        if dp[0][self.full] == 0:
            raise ValueError('The instance has no feasible trees')
        remaining = self.full
        parents = {}
        for v in range(self.N):
            ticket = rng.randrange(dp[v][remaining])
            chosen = None
            for c in submasks(remaining):
                weight = a[v][c] * dp[v+1][remaining ^ c]
                if ticket < weight:
                    chosen = c
                    break
                ticket -= weight
            assert chosen is not None
            for bit in range(self.n):
                if chosen & (1 << bit):
                    parents[self.order[bit+1]] = self.order[v]
            remaining ^= chosen
        assert remaining == 0
        return parents

    def sample_fast(self, rng=None, factors=None):
        """Count-guided edge self-reduction; O(n^5*2^n) ring operations."""
        rng = Random() if rng is None else rng
        a = self.base if factors is None else factors
        total = self.count_fast(a)
        if not total:
            raise ValueError('The instance has no feasible trees')
        fixed = {}
        for c in range(1, self.N):
            child = self.order[c]
            weights = []
            for p in range(c):
                trial = dict(fixed)
                trial[child] = self.order[p]
                required = self.factors(trial)
                conditioned = [[x*y for x, y in zip(row, req)]
                               for row, req in zip(a, required)]
                weights.append(self.count_fast(conditioned))
            assert sum(weights) == total
            ticket = rng.randrange(total)
            for p, weight in enumerate(weights):
                if ticket < weight:
                    fixed[child] = self.order[p]
                    total = weight
                    break
                ticket -= weight
        assert total == 1
        return fixed

    def edge_marginals(self):
        total = self.count_fast()
        if not total:
            raise ValueError('The instance has no feasible trees')
        return {(self.order[p], self.order[c]):
                Fraction(self.count_fast(self.factors({self.order[c]: self.order[p]})), total)
                for c in range(1, self.N) for p in range(c)}

    def validate(self, parents):
        if set(parents) != set(self.order[1:]):
            return False
        masks = [0] * self.N
        for child, parent in parents.items():
            if parent not in self.inverse:
                return False
            masks[self.inverse[parent]] |= 1 << (self.inverse[child]-1)
        return all(self.base[v][masks[v]] for v in range(self.N))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON with frequencies (mutation rows), optional root')
    ap.add_argument('--samples', type=int, default=1)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--method', choices=('fast', 'suffix'), default='suffix')
    args = ap.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    instance = Instance(data['frequencies'], data.get('root'))
    total = instance.count_fast()
    rng = Random(args.seed)
    samples = []
    if total and args.method == 'suffix':
        table = instance.suffix_table()
        samples = [instance.sample_suffix(rng, table=table) for _ in range(args.samples)]
    elif total:
        samples = [instance.sample_fast(rng) for _ in range(args.samples)]
    print(json.dumps({'count': total, 'method': args.method, 'samples': samples},
                     sort_keys=True))

if __name__ == '__main__':
    main()
