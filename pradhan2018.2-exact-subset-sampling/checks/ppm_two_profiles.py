#!/usr/bin/env python3
"""Exact PPM sampler for at most two nonzero frequency profiles, plus zeros.

All mutation labels are retained. No subset tables or proposed-tree rejection is used.
The root is a specified observed mutation. Label-dependent extra constraints
are outside this structural specialization.
"""
from __future__ import annotations
import argparse
import json
import sys
from fractions import Fraction
from heapq import heapify, heappop, heappush
from math import factorial
from random import Random
from ppm_sampler import rational


def lah_weights(b, limit):
    """L(b,l)=b!/l! * binom(b-1,l-1), via an exact integer recurrence."""
    if not b:
        return [1]
    result, weight = [], factorial(b)
    for ell in range(1, min(b, limit)+1):
        result.append(weight)
        if ell < min(b, limit):
            numerator, denominator = weight*(b-ell), ell*(ell+1)
            assert numerator % denominator == 0
            weight = numerator//denominator
    return result


def prufer_tree(vertices, sequence):
    degree = {v: 1 for v in vertices}
    for v in sequence:
        degree[v] += 1
    leaves = [v for v in vertices if degree[v] == 1]
    heapify(leaves)
    edges = []
    for v in sequence:
        leaf = heappop(leaves)
        edges.append((leaf, v))
        degree[leaf] -= 1
        degree[v] -= 1
        if degree[v] == 1:
            heappush(leaves, v)
    if len(vertices) > 1:
        assert len(leaves) == 2
        edges.append(tuple(leaves))
    return edges


def orient(edges, root):
    adjacency = {}
    for u, v in edges:
        adjacency.setdefault(u, []).append(v)
        adjacency.setdefault(v, []).append(u)
    parents, todo = {}, [root]
    for u in todo:
        for v in adjacency.get(u, []):
            if v != root and v not in parents:
                parents[v] = u
                todo.append(v)
    return parents


class TwoProfileInstance:
    def __init__(self, frequencies, root=0):
        self.f = tuple(tuple(rational(x) for x in row) for row in frequencies)
        if not self.f or not self.f[0] or any(len(row) != len(self.f[0]) for row in self.f):
            raise ValueError('A nonempty rectangular frequency matrix is required')
        if any(x < 0 or x > 1 for row in self.f for x in row):
            raise ValueError('Frequencies must lie in [0,1]')
        if root not in range(len(self.f)):
            raise ValueError('Root must be an observed row index')
        if any(any(x > y for x, y in zip(row, self.f[root])) for row in self.f):
            raise ValueError('The chosen root does not dominate every mutation')
        self.root = root
        self.zeros = [v for v, row in enumerate(self.f) if not any(row)]
        self.positive = [v for v, row in enumerate(self.f) if any(row)]
        profiles = sorted({self.f[v] for v in self.positive}, key=lambda x: (-sum(x), x))
        if len(profiles) > 2:
            raise ValueError('This specialization permits at most two nonzero profiles')
        self.profiles = profiles
        self.top = [v for v in self.positive if self.f[v] == self.f[root]]
        self.bottom = [v for v in self.positive if self.f[v] != self.f[root]]
        self.capacity = (min(int(x//y) for x, y in zip(profiles[0], profiles[1]) if y)
                         if self.bottom else 0)
        self.weights = lah_weights(len(self.bottom), self.capacity)

    def count(self):
        q, z = len(self.positive), len(self.zeros)
        if not q:
            return 1 if z == 1 else z**(z-2)
        positive_count = factorial(len(self.top)-1)*sum(self.weights)
        return positive_count * (q*(q+z)**(z-1) if z else 1)

    def sample(self, rng=None):
        rng = Random() if rng is None else rng
        q, z = len(self.positive), len(self.zeros)
        if not q:
            if z == 1:
                return {}
            sequence = [rng.choice(self.zeros) for _ in range(z-2)]
            return orient(prufer_tree(self.zeros, sequence), self.root)
        top_chain = [v for v in self.top if v != self.root]
        rng.shuffle(top_chain)
        top_chain.insert(0, self.root)
        parents = {child: parent for parent, child in zip(top_chain, top_chain[1:])}
        if self.bottom:
            ticket = rng.randrange(sum(self.weights))
            for ell, weight in enumerate(self.weights, 1):
                if ticket < weight:
                    break
                ticket -= weight
            labels = self.bottom[:]
            rng.shuffle(labels)
            cuts = set(rng.sample(range(1, len(labels)), ell-1))
            for j, child in enumerate(labels):
                parents[child] = top_chain[-1] if j == 0 or j in cuts else labels[j-1]
        if z:
            # The collapsed positive core has weight q; every zero label has weight 1.
            sink, sequence = -1, []
            for _ in range(z-1):
                ticket = rng.randrange(q+z)
                sequence.append(sink if ticket < q else self.zeros[ticket-q])
            forest = orient(prufer_tree([sink]+self.zeros, sequence), sink)
            parents.update({child: rng.choice(self.positive) if parent == sink else parent
                            for child, parent in forest.items()})
        return parents

    def validate(self, parents):
        N, samples = len(self.f), len(self.f[0])
        if set(parents) != set(range(N)) - {self.root}:
            return False
        totals = [[Fraction(0)] * samples for _ in range(N)]
        for child, parent in parents.items():
            if parent not in range(N):
                return False
            for s in range(samples):
                totals[parent][s] += self.f[child][s]
        if any(totals[v][s] > self.f[v][s] for v in range(N) for s in range(samples)):
            return False
        colors = [0] * N
        colors[self.root] = 2
        for v in parents:
            path = []
            while colors[v] == 0:
                colors[v] = 1
                path.append(v)
                v = parents[v]
            if colors[v] == 1:
                return False
            for u in path:
                colors[u] = 2
        return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON frequency rows and fixed root index')
    ap.add_argument('--samples', type=int, default=1)
    ap.add_argument('--seed', type=int, default=0)
    args = ap.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    instance = TwoProfileInstance(data['frequencies'], data.get('root', 0))
    rng = Random(args.seed)
    # Exact counts can legitimately exceed Python's default decimal-output limit.
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    print(json.dumps({'count': instance.count(), 'root': instance.root,
                     'samples': [instance.sample(rng) for _ in range(args.samples)]}, sort_keys=True))


if __name__ == '__main__':
    main()
