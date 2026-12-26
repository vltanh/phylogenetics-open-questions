"""Exactly calibrated partition priors on an elicitation forest.

Only the Python standard library is used. Probabilities and returned masses are
fractions. Sampling uses exact integer draws, including at probabilities 0 and 1.
Vertices are 0,...,n-1; partitions are represented by arbitrary equality labels.
The graph describes elicited pairs, not a phylogenetic tree.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb
import random


class UnionFind:
    def __init__(self, n):
        self.parent = list(range(n))

    def find(self, x):
        while x != self.parent[x]:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, x, y):
        x, y = self.find(x), self.find(y)
        if x == y:
            return False
        self.parent[y] = x
        return True


def canonical(labels):
    """Use labels in their order of first appearance."""
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in labels)


@lru_cache(None)
def bell(n):
    if n < 0:
        raise ValueError("negative Bell index")
    if n == 0:
        return 1
    return sum(comb(n - 1, j) * bell(j) for j in range(n))


def graphical_bell(vertices, edges):
    """Number of proper set partitions of any forest of these dimensions."""
    if not 0 <= edges < vertices or vertices < 1:
        raise ValueError("expected a nonempty forest")
    return sum((-1) ** j * comb(edges, j) * bell(vertices - j)
               for j in range(edges + 1))


class ForestPrior:
    def __init__(self, n, edges, probabilities):
        if n < 1:
            raise ValueError("at least one individual is required")
        self.n = n
        self.edges = tuple(tuple(e) for e in edges)
        self.p = tuple(Fraction(str(p)) if isinstance(p, float)
                       else Fraction(p) for p in probabilities)
        if len(self.edges) != len(self.p):
            raise ValueError("one probability per edge is required")
        uf = UnionFind(n)
        for (u, v), p in zip(self.edges, self.p):
            if not (0 <= u < n and 0 <= v < n) or u == v:
                raise ValueError("invalid edge")
            if not 0 <= p <= 1:
                raise ValueError("probabilities must be in [0,1]")
            if not uf.join(u, v):
                raise ValueError("elicitation graph must be a simple forest")

    def pattern(self, labels):
        if len(labels) != self.n:
            raise ValueError("one partition label per individual is required")
        return tuple(labels[u] == labels[v] for u, v in self.edges)

    def pattern_mass(self, pattern):
        if len(pattern) != len(self.edges):
            raise ValueError("one bit per edge is required")
        ans = Fraction(1)
        for same, p in zip(pattern, self.p):
            ans *= p if same else 1 - p
        return ans

    def fiber_count(self, pattern):
        if len(pattern) != len(self.edges):
            raise ValueError("one bit per edge is required")
        equal = sum(bool(x) for x in pattern)
        return graphical_bell(self.n - equal, len(self.edges) - equal)

    def mass(self, labels):
        pattern = self.pattern(labels)
        return self.pattern_mass(pattern) / self.fiber_count(pattern)

    def _quotient(self, pattern):
        """Contract equal edges and return a parent-before-child forest order."""
        if len(pattern) != len(self.edges):
            raise ValueError("one bit per edge is required")
        uf = UnionFind(self.n)
        for same, (u, v) in zip(pattern, self.edges):
            if same:
                uf.join(u, v)
        groups = {}
        for v in range(self.n):
            groups.setdefault(uf.find(v), []).append(v)
        components = sorted(groups.values(), key=lambda xs: xs[0])
        vertex_component = [0] * self.n
        for i, xs in enumerate(components):
            for x in xs:
                vertex_component[x] = i
        adjacency = [[] for _ in components]
        for same, (u, v) in zip(pattern, self.edges):
            if not same:
                a, b = vertex_component[u], vertex_component[v]
                adjacency[a].append(b)
                adjacency[b].append(a)
        order, parents, seen = [], [], set()
        for root in range(len(components)):
            if root in seen:
                continue
            stack = [(root, -1)]
            while stack:
                node, parent_position = stack.pop()
                if node in seen:
                    raise AssertionError("contraction unexpectedly created a cycle")
                seen.add(node)
                position = len(order)
                order.append(node)
                parents.append(parent_position)
                for child in sorted(adjacency[node], reverse=True):
                    if child not in seen:
                        stack.append((child, position))
        return components, order, parents

    def _completion_plan(self, pattern):
        components, order, parents = self._quotient(pattern)
        size = len(order)
        # H[i][b] counts extensions of any admissible prefix with b blocks.
        # The first i positions can use at most i blocks.
        table = [[0] * (size + 2) for _ in range(size + 1)]
        for b in range(size + 1):
            table[size][b] = 1
        for i in range(size - 1, -1, -1):
            for b in range(i + 1):
                old = b if parents[i] == -1 else max(b - 1, 0)
                table[i][b] = old * table[i + 1][b] + table[i + 1][b + 1]
        assert table[0][0] == self.fiber_count(pattern)
        return components, order, parents, table

    def unrank_completion(self, pattern, rank):
        """Bijection from integers [0,C(pattern)) to compatible partitions.

        Precomputation and unranking together use O(n^2) integer operations.
        This gives a finite exact sampler without rejection or a mixing bound.
        """
        components, order, parents, table = self._completion_plan(pattern)
        if not 0 <= rank < table[0][0]:
            raise ValueError("completion rank out of range")
        colors, blocks = [], 0
        for i, node in enumerate(order):
            excluded = None if parents[i] == -1 else colors[parents[i]]
            choices = [c for c in range(blocks) if c != excluded] + [blocks]
            for color in choices:
                next_blocks = blocks + (color == blocks)
                weight = table[i + 1][next_blocks]
                if rank < weight:
                    colors.append(color)
                    blocks = next_blocks
                    break
                rank -= weight
            else:
                raise AssertionError("invalid completion table")
        labels = [None] * self.n
        for node, color in zip(order, colors):
            for v in components[node]:
                labels[v] = color
        return canonical(labels)

    def sample(self, rng=None):
        rng = random.SystemRandom() if rng is None else rng
        pattern = tuple(rng.randrange(p.denominator) < p.numerator for p in self.p)
        return self.unrank_completion(pattern, rng.randrange(self.fiber_count(pattern)))


def recalibrate(base, pattern, target):
    """Preserve conditional weights in each fiber of a finite model.

    Input dictionaries give nonnegative rational state weights and desired
    pattern probabilities. Missing target entries have mass zero.
    """
    base = {x: Fraction(m) for x, m in base.items()}
    target = {a: Fraction(q) for a, q in target.items()}
    if any(m < 0 for m in base.values()):
        raise ValueError("negative base weight")
    if any(q < 0 for q in target.values()) or sum(target.values()) != 1:
        raise ValueError("target must be a probability distribution")
    patterns = {x: pattern(x) for x in base}
    totals = {}
    for x, a in patterns.items():
        totals[a] = totals.get(a, 0) + base[x]
    if any(q and not totals.get(a) for a, q in target.items()):
        raise ValueError("target requires an unsupported pattern")
    return {x: base[x] * target.get(a, 0) / totals[a] if totals[a] else Fraction(0)
            for x, a in patterns.items()}


def glue(left, right):
    """Glue two finite laws of partitions along their common individuals.

    A partition is a frozenset of nonempty disjoint frozensets. Within each
    input law the union of blocks must be the same for every partition.
    """
    def checked(law):
        law = {p: Fraction(m) for p, m in law.items()}
        if any(m < 0 for m in law.values()) or sum(law.values()) != 1:
            raise ValueError("a partition law must be normalized and nonnegative")
        domain = frozenset().union(*next(iter(law)))
        for p in law:
            if (any(not b for b in p) or sum(map(len, p)) != len(domain)
                    or frozenset().union(*p) != domain):
                raise ValueError("invalid partition or inconsistent domain")
        return domain, law

    ldom, left = checked(left)
    rdom, right = checked(right)
    common = ldom & rdom

    def by_separator(law):
        split, totals = {}, {}
        for p, m in law.items():
            if m:
                trace = frozenset(b & common for b in p if b & common)
                split.setdefault(trace, []).append((p, m))
                totals[trace] = totals.get(trace, 0) + m
        return split, totals

    lparts, ls = by_separator(left)
    rparts, rs = by_separator(right)
    if ls != rs:
        raise ValueError("separator laws disagree")
    result = {}
    for trace, total in ls.items():
        for p, a in lparts[trace]:
            for q, b in rparts[trace]:
                blocks = {c for c in p | q if not c & common}
                mates = {c & common: c for c in p if c & common}
                blocks.update(c | mates[c & common] for c in q if c & common)
                key = frozenset(blocks)
                result[key] = result.get(key, 0) + a * b / total
    return result


if __name__ == "__main__":
    prior = ForestPrior(3, [(0, 1), (1, 2)], [Fraction(1, 2)] * 2)
    for labels in [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0), (0, 1, 2)]:
        print(labels, prior.mass(labels))
