#!/usr/bin/env python3
"""Research checkpoint: exact PPM counting/sampling compressed by equal profiles.

Original model, fixed observed root, no label-dependent side constraints.
Polynomials are multivariate exponential generating functions in profile types.
This checkpoint is not yet part of the matched paper/Lean submission.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from heapq import heapify, heappop, heappush
from itertools import product
from math import comb, factorial, lcm
from random import Random


def rational(x):
    if isinstance(x, float):
        raise TypeError('Use exact integer/rational input')
    return Q(x)


def choose_weighted(items, rng):
    items = [(obj, Q(w)) for obj, w in items if w]
    denominator = reduce(lcm, (w.denominator for _, w in items), 1)
    weights = [(obj, int(w * denominator)) for obj, w in items]
    total = sum(w for _, w in weights)
    if not total:
        raise ValueError('Empty choice space')
    ticket = rng.randrange(total)
    for obj, weight in weights:
        if ticket < weight:
            return obj
        ticket -= weight
    raise AssertionError


def decode_prufer(vertices, sequence):
    degree = {v: 1 for v in vertices}
    for v in sequence:
        degree[v] += 1
    leaves = [v for v, d in degree.items() if d == 1]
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


class ProfileInstance:
    def __init__(self, frequencies, root=0, *, build_tables=True):
        self.f = tuple(tuple(rational(x) for x in row) for row in frequencies)
        if not self.f or not self.f[0] or any(len(x) != len(self.f[0]) for x in self.f):
            raise ValueError('Nonempty rectangular frequencies required')
        if any(x < 0 or x > 1 for row in self.f for x in row):
            raise ValueError('Frequencies must lie in [0,1]')
        if root not in range(len(self.f)):
            raise ValueError('Invalid root')
        if any(any(x > y for x, y in zip(row, self.f[root])) for row in self.f):
            raise ValueError('Chosen root does not dominate all profiles')
        self.root = root
        self.zeros = [v for v, row in enumerate(self.f) if not any(row)]
        self.positive = [v for v, row in enumerate(self.f) if any(row)]
        self.profiles = sorted({self.f[v] for v in self.positive}, key=lambda x: (-sum(x), x))
        self.k = len(self.profiles)
        self.typ = {v: self.profiles.index(self.f[v]) for v in self.positive}
        self.labels = [[v for v in self.positive if self.typ[v] == i] for i in range(self.k)]
        self.bounds = tuple(map(len, self.labels))
        self.zero = (0,) * self.k
        self.one = {self.zero: Q(1)}
        self.trees = [None] * self.k
        self.terms = [None] * self.k
        self.powers = [None] * self.k
        if not build_tables:
            return
        for i in reversed(range(self.k)):
            lower = [j for j in range(i+1, self.k)
                     if all(x <= y for x, y in zip(self.profiles[j], self.profiles[i]))]
            terms, forest = [], {}
            caps = [min(self.bounds[j], min(int(x//y) for x, y in
                    zip(self.profiles[i], self.profiles[j]) if y)) for j in lower]
            for counts in product(*(range(cap+1) for cap in caps)):
                if any(sum(c*self.profiles[j][s] for j, c in zip(lower, counts)) > cap
                       for s, cap in enumerate(self.profiles[i])):
                    continue
                c = [0] * self.k
                poly, divisor = self.one, 1
                for j, number in zip(lower, counts):
                    c[j] = number
                    poly = self.mul(poly, self.powers[j][number])
                    divisor *= factorial(number)
                if not poly:
                    continue
                terms.append((tuple(c), poly, divisor))
                for degree, coefficient in poly.items():
                    forest[degree] = forest.get(degree, Q(0)) + coefficient/divisor
            self.terms[i] = terms
            tree = {}
            for degree, coefficient in forest.items():
                assert degree[i] == 0
                for length in range(1, self.bounds[i]+1):
                    key = list(degree)
                    key[i] = length
                    tree[tuple(key)] = coefficient
            self.trees[i] = tree
            powers = [self.one]
            upper_caps = [min(self.bounds[i], min(int(x//y) for x, y in
                          zip(self.profiles[h], self.profiles[i]) if y))
                          for h in range(i) if all(x >= y for x, y in
                          zip(self.profiles[h], self.profiles[i]))]
            for _ in range(max(upper_caps, default=0)):
                powers.append(self.mul(powers[-1], tree))
            self.powers[i] = powers

    def mul(self, p, q):
        result = {}
        for u, a in p.items():
            for v, b in q.items():
                w = tuple(x+y for x, y in zip(u, v))
                if all(x <= m for x, m in zip(w, self.bounds)):
                    result[w] = result.get(w, Q(0)) + a*b
        return result

    def positive_count(self):
        if not self.positive:
            return 1
        i = self.typ[self.root]
        factor = 1
        for j, count in enumerate(self.bounds):
            factor *= factorial(count - (i == j))
        answer = factor * self.trees[i].get(self.bounds, Q(0))
        assert answer.denominator == 1
        return int(answer)

    def count(self):
        q, z = len(self.positive), len(self.zeros)
        if q == 0:
            return 1 if z == 1 else z**(z-2)
        grafts = q*(q+z)**(z-1) if z else 1
        return self.positive_count()*grafts

    def _sample_positive(self, i, labels, root, rng):
        counts = tuple(map(len, labels))
        assert self.trees[i].get(counts, 0)
        rest_i = [v for v in labels[i] if v != root]
        rng.shuffle(rest_i)
        chain = [root] + rest_i
        parents = {child: parent for parent, child in zip(chain, chain[1:])}
        remaining = [row[:] for row in labels]
        remaining[i] = []
        degrees = tuple(map(len, remaining))
        selected = choose_weighted(((term, term[1].get(degrees, 0)/term[2])
                                    for term in self.terms[i]), rng)
        child_counts, _, _ = selected
        child_types = [j for j, c in enumerate(child_counts) for _ in range(c)]
        suffix = [None] * (len(child_types)+1)
        suffix[-1] = self.one
        for h in reversed(range(len(child_types))):
            suffix[h] = self.mul(self.trees[child_types[h]], suffix[h+1])
        for h, j in enumerate(child_types):
            possibilities = []
            for u, coefficient in self.trees[j].items():
                v = tuple(x-y for x, y in zip(degrees, u))
                if min(v, default=0) >= 0:
                    possibilities.append((u, coefficient*suffix[h+1].get(v, 0)))
            allocation = choose_weighted(possibilities, rng)
            child_labels = []
            for t, amount in enumerate(allocation):
                selected_labels = rng.sample(remaining[t], amount)
                selected_set = set(selected_labels)
                remaining[t] = [v for v in remaining[t] if v not in selected_set]
                child_labels.append(selected_labels)
            child_root = rng.choice(child_labels[j])
            parents[child_root] = chain[-1]
            parents.update(self._sample_positive(j, child_labels, child_root, rng))
            degrees = tuple(map(len, remaining))
        assert not any(degrees)
        return parents

    def sample(self, rng=None):
        rng = Random() if rng is None else rng
        q, z = len(self.positive), len(self.zeros)
        if not q:
            if z == 1:
                return {}
            sequence = [rng.choice(self.zeros) for _ in range(z-2)]
            return orient(decode_prufer(self.zeros, sequence), self.root)
        parents = self._sample_positive(self.typ[self.root], self.labels, self.root, rng)
        if not z:
            return parents
        sink = -1
        sequence = []
        for _ in range(z-1):
            ticket = rng.randrange(q+z)
            sequence.append(sink if ticket < q else self.zeros[ticket-q])
        forest = orient(decode_prufer([sink]+self.zeros, sequence), sink)
        parents.update({child: rng.choice(self.positive) if parent == sink else parent
                        for child, parent in forest.items()})
        return parents

    def validate(self, parents):
        N, samples = len(self.f), len(self.f[0])
        if set(parents) != set(range(N)) - {self.root}:
            return False
        totals = [[Q(0)] * samples for _ in range(N)]
        for child, parent in parents.items():
            if parent not in range(N):
                return False
            for sample in range(samples):
                totals[parent][sample] += self.f[child][sample]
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


def two_profile_count(top, bottom, branching_capacity):
    """Fixed root in top class; bottom chains counted by unsigned Lah numbers."""
    return factorial(top-1) * (sum(factorial(bottom)//factorial(parts) *
             comb(bottom-1, parts-1)
             for parts in range(1, min(bottom, branching_capacity)+1))
             if bottom else 1)


class TwoProfileInstance(ProfileInstance):
    """Closed-form counts and linear-choice generation, without polynomial tables."""
    def __init__(self, frequencies, root=0):
        super().__init__(frequencies, root, build_tables=False)
        if self.k > 2:
            raise ValueError('At most two positive frequency profiles required')
        self.capacity = (min(int(x//y) for x, y in
                             zip(self.profiles[0], self.profiles[1]) if y)
                         if self.k == 2 else 0)

    def positive_count(self):
        if not self.k:
            return 1
        return two_profile_count(self.bounds[0], self.bounds[1] if self.k == 2 else 0,
                                 self.capacity)

    def sample(self, rng=None):
        rng = Random() if rng is None else rng
        if not self.positive:
            return super().sample(rng)
        chain = [v for v in self.labels[0] if v != self.root]
        rng.shuffle(chain)
        chain.insert(0, self.root)
        parents = {child: parent for parent, child in zip(chain, chain[1:])}
        if self.k == 2:
            labels = self.labels[1][:]
            b = len(labels)
            bfactorial = factorial(b)
            parts = choose_weighted(((ell, bfactorial//factorial(ell)*comb(b-1,ell-1))
                                     for ell in range(1,min(b,self.capacity)+1)), rng)
            rng.shuffle(labels)
            cuts = set(rng.sample(range(1,b), parts-1))
            for j, child in enumerate(labels):
                parents[child] = chain[-1] if j == 0 or j in cuts else labels[j-1]
        q, z = len(self.positive), len(self.zeros)
        if z:
            sequence = []
            for _ in range(z-1):
                ticket = rng.randrange(q+z)
                sequence.append(-1 if ticket < q else self.zeros[ticket-q])
            forest = orient(decode_prufer([-1]+self.zeros, sequence), -1)
            parents.update({child: rng.choice(self.positive) if parent == -1 else parent
                            for child, parent in forest.items()})
        return parents
