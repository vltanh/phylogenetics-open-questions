#!/usr/bin/env python3
"""Exact counting, word ranking and uniform unranked tree-child networks.

Uses the word recurrence of Chang--Fuchs--Liu--Wallner--Yu (2024),
Proposition 3.7.  All decisions use integer arithmetic.  No MCMC is used.
The direct path-component decoder is documented and proved in docs/paper.tex.
"""

from __future__ import annotations

import argparse
import json
import math
import random
from bisect import bisect_right
from dataclasses import dataclass
from typing import Callable, Iterable


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def subset_unrank(size: int, count: int, rank: int) -> tuple[int, ...]:
    """Lexicographic unranking of count-subsets of range(size)."""
    if not 0 <= rank < choose(size, count):
        raise ValueError("subset rank out of range")
    out = []
    lo = 0
    for remain in range(count, 0, -1):
        for v in range(lo, size):
            block = choose(size - v - 1, remain - 1)
            if rank < block:
                out.append(v)
                lo = v + 1
                break
            rank -= block
    return tuple(out)


def subset_rank(size: int, subset: Iterable[int]) -> int:
    subset = tuple(subset)
    if tuple(sorted(set(subset))) != subset or any(v < 0 or v >= size for v in subset):
        raise ValueError("invalid subset")
    rank, lo = 0, 0
    for i, v in enumerate(subset):
        for x in range(lo, v):
            rank += choose(size - x - 1, len(subset) - i - 1)
        lo = v + 1
    return rank


def permutation_unrank(n: int, rank: int) -> tuple[int, ...]:
    if not 0 <= rank < math.factorial(n):
        raise ValueError("permutation rank out of range")
    unused, out = list(range(1, n + 1)), []
    for r in range(n, 0, -1):
        digit, rank = divmod(rank, math.factorial(r - 1))
        out.append(unused.pop(digit))
    return tuple(out)


def permutation_rank(perm: Iterable[int]) -> int:
    perm = tuple(perm)
    unused, rank = list(range(1, len(perm) + 1)), 0
    if sorted(perm) != unused:
        raise ValueError("invalid permutation")
    for i, value in enumerate(perm):
        digit = unused.index(value)
        rank += digit * math.factorial(len(perm) - i - 1)
        unused.pop(digit)
    return rank


def word_data(word: Iterable[int], d: int) -> tuple[int, int, list[list[int]]]:
    """Validate the two ordered terminal-occurrence chains of a code word."""
    word = tuple(word)
    if d < 2 or any(not isinstance(a, int) or a < 1 for a in word):
        raise ValueError("d must be at least two; letters are positive integers")
    q = max(word, default=0)
    positions = [[] for _ in range(q + 1)]
    for p, a in enumerate(word):
        positions[a].append(p)
    if any(len(positions[a]) not in (2, d + 1) for a in range(1, q + 1)):
        raise ValueError("each letter must occur twice or d+1 times")
    last = [positions[a][-1] for a in range(1, q + 1)]
    penult = [positions[a][-2] for a in range(1, q + 1)]
    if any(u >= v for u, v in zip(last, last[1:])) or any(u >= v for u, v in zip(penult, penult[1:])):
        raise ValueError("terminal occurrences must increase with the letter")
    k = sum(len(positions[a]) == d + 1 for a in range(1, q + 1))
    return q, k, positions


def literal_prefix_valid(word: Iterable[int], d: int) -> bool:
    """Independent literal test of Chang et al. Definition 3.1."""
    word = tuple(word)
    q = max(word, default=0)
    if d < 2 or any(a < 1 for a in word):
        return False
    multiplicity = [word.count(a) for a in range(1, q + 1)]
    if any(m not in (2, d + 1) for m in multiplicity):
        return False
    seen = [d - 1 if m == 2 else 0 for m in multiplicity]
    for a in word:
        seen[a - 1] += 1
        for i in range(q):
            if seen[i] > d - 2 and any(seen[i] < seen[j] for j in range(i + 1, q)):
                return False
    return True


class Counts:
    """Prefix-summed exact recurrence, storing all sizes through leaves-1.

    cap optionally limits reticulation counts.  For fixed d, table construction
    uses O(leaves^2 (cap+1)) arithmetic operations and integer cells.
    """

    def __init__(self, leaves: int, d: int = 2, cap: int | None = None):
        if leaves < 1 or d < 2:
            raise ValueError("leaves >= 1 and d >= 2 are required")
        self.leaves, self.d = leaves, d
        self.q = leaves - 1
        self.cap = self.q if cap is None else min(cap, self.q)
        if self.cap < 0:
            raise ValueError("cap must be nonnegative")
        # prefix[q][k][m] = sum_{j <= m} b(q,k,j); index zero is zero.
        self.prefix = [[[] for _ in range(self.cap + 1)] for _ in range(self.q + 1)]
        if self.q:
            self.prefix[1][0] = [0, 1]
            if self.cap:
                self.prefix[1][1] = [0, 1]
        for q in range(2, self.q + 1):
            for k in range(min(q, self.cap) + 1):
                row = [0]
                for m in range(1, q + 1):
                    short = self.sum(q - 1, k, m)
                    long = choose(q + m + k * (d - 1) - 2, d - 1) * self.sum(q - 1, k - 1, m)
                    row.append(row[-1] + short + long)
                self.prefix[q][k] = row

    def sum(self, q: int, k: int, m: int) -> int:
        if q < 1 or k < 0 or k > min(q, self.cap) or m < 1:
            return 0
        row = self.prefix[q][k]
        return row[min(m, q)] if row else 0

    def words(self, k: int, q: int | None = None) -> int:
        q = self.q if q is None else q
        if q == 0:
            return int(k == 0)
        return self.sum(q, k, q)

    def networks(self, k: int) -> int:
        if not 0 <= k <= self.cap:
            return 0
        numerator = math.factorial(self.leaves) * self.words(k)
        denominator = 1 << (self.leaves - k - 1)
        quotient, remainder = divmod(numerator, denominator)
        if remainder:
            raise ArithmeticError("published constant-fibre identity is not integral")
        return quotient

    def unrank(self, k: int, rank: int) -> tuple[int, ...]:
        if not 0 <= rank < self.words(k):
            raise ValueError("word rank out of range")
        if self.q == 0:
            return ()
        steps = []
        q = self.q
        while q > 1:
            row = self.prefix[q][k]
            m = bisect_right(row, rank)
            rank -= row[m - 1]
            short = self.sum(q - 1, k, m)
            long = rank >= short
            variant = 0
            if long:
                rank -= short
                ways = choose(q + m + k * (self.d - 1) - 2, self.d - 1)
                rank, variant = divmod(rank, ways)
            steps.append((q, m, long, variant))
            k -= int(long)
            q -= 1
        word = [1] * (self.d + 1 if k else 2)
        for q, m, long, variant in reversed(steps):
            cut = len(word) - (q - m)
            before, after = word[:cut], word[cut:]
            if long:
                size = cut + self.d - 1
                positions = set(subset_unrank(size, self.d - 1, variant))
                old = iter(before)
                before = [q if p in positions else next(old) for p in range(size)]
            word = before + [q] + after + [q]
        return tuple(word)

    def rank(self, word: Iterable[int]) -> tuple[int, int]:
        word = tuple(word)
        q, k, positions = word_data(word, self.d)
        if q != self.q or k > self.cap:
            raise ValueError("word does not belong to this table")
        original_k, steps = k, []
        while q > 1:
            occurrence = [p for p, a in enumerate(word) if a == q]
            penult = occurrence[-2]
            m = q - (len(word) - penult - 2)
            long = len(occurrence) == self.d + 1
            variant = subset_rank(penult, occurrence[:-2]) if long else 0
            steps.append((q, k, m, long, variant))
            word = tuple(a for a in word if a != q)
            k -= int(long)
            q -= 1
        rank = 0
        for q, k, m, long, variant in reversed(steps):
            if long:
                ways = choose(q + m + k * (self.d - 1) - 2, self.d - 1)
                rank = self.sum(q - 1, k, m) + ways * rank + variant
            rank += self.sum(q, k, m - 1)
        return original_k, rank

    def sample(self, k: int, randbelow: Callable[[int], int] | None = None) -> "Network":
        """Uniform conditional topology using one uniform decorated-code rank."""
        randbelow = random.SystemRandom().randrange if randbelow is None else randbelow
        codes = math.factorial(self.leaves) * self.words(k)
        if not codes:
            raise ValueError("empty network class")
        word_rank, leaf_rank = divmod(randbelow(codes), math.factorial(self.leaves))
        return decode(self.unrank(k, word_rank), permutation_unrank(self.leaves, leaf_rank), self.d)[0]

    def sample_any(self, activity_numerator: int = 1, activity_denominator: int = 1,
                   randbelow: Callable[[int], int] | None = None) -> "Network":
        """Sample topology weight (a/b)^k over 0 <= k <= cap; a=0 permits trees.

        For a=b=1 this is uniform over unranked topologies with cap reticulations.
        The 2^k correction is essential; unweighted code counts are biased.
        """
        if activity_numerator < 0 or activity_denominator < 1:
            raise ValueError("activity must be a nonnegative rational")
        randbelow = random.SystemRandom().randrange if randbelow is None else randbelow
        a, b = activity_numerator, activity_denominator
        weights = [(1 << k) * self.words(k) * a**k * b**(self.cap - k)
                   for k in range(self.cap + 1)]
        rank = randbelow(sum(weights))
        for k, weight in enumerate(weights):
            if rank < weight:
                return self.sample(k, randbelow)
            rank -= weight
        raise AssertionError("unreachable")


@dataclass(frozen=True)
class Network:
    root: int
    edges: tuple[tuple[int, int], ...]
    leaves: tuple[tuple[int, int], ...]  # node, taxon

    def adjacency(self):
        nodes = {self.root} | {v for edge in self.edges for v in edge}
        children = {v: [] for v in nodes}
        parents = {v: [] for v in nodes}
        for u, v in self.edges:
            children[u].append(v)
            parents[v].append(u)
        return children, parents

    def validate(self, d: int) -> tuple[int, int]:
        children, parents = self.adjacency()
        leaf = dict(self.leaves)
        if len(set(self.edges)) != len(self.edges) or len(leaf) != len(self.leaves):
            raise ValueError("parallel edges or repeated leaf vertices")
        if not _is_permutation(tuple(leaf.values()), len(leaf)):
            raise ValueError("leaf labels are not a permutation")
        if self.root not in children or parents[self.root] or len(children[self.root]) != 1:
            raise ValueError("invalid planted root")
        retic = 0
        for v in children:
            indeg, outdeg = len(parents[v]), len(children[v])
            if v == self.root:
                continue
            if v in leaf:
                if (indeg, outdeg) != (1, 0):
                    raise ValueError("invalid leaf")
            elif (indeg, outdeg) == (d, 1):
                retic += 1
            elif (indeg, outdeg) != (1, 2):
                raise ValueError("invalid internal degree")
            if outdeg and not any(len(parents[w]) == 1 for w in children[v]):
                raise ValueError("tree-child condition fails")
        pending = {v: len(parents[v]) for v in children}
        queue, reached = [self.root], []
        for v in queue:
            reached.append(v)
            for w in children[v]:
                pending[w] -= 1
                if pending[w] == 0:
                    queue.append(w)
        if len(reached) != len(children):
            raise ValueError("cycle or inaccessible vertex")
        return len(leaf), retic

    def canonical(self):
        """Complete leaf-fixing graph invariant from unique tree-path witnesses.

        Each vertex has a path to a named leaf using only indegree-one children.
        The smallest (leaf, distance) is injective because such paths have unique
        predecessors.  This is independent of code words and internal node IDs.
        """
        children, parents = self.adjacency()
        keys = {v: (a, 0) for v, a in self.leaves}
        pending = {v: sum(len(parents[w]) == 1 for w in children[v]) for v in children}
        queue = [v for v, _ in self.leaves]
        for w in queue:
            if len(parents[w]) != 1:
                continue
            v = parents[w][0]
            candidate = (keys[w][0], keys[w][1] + 1)
            keys[v] = min(keys.get(v, candidate), candidate)
            pending[v] -= 1
            if pending[v] == 0:
                queue.append(v)
        if len(keys) != len(children) or len(set(keys.values())) != len(keys):
            raise ValueError("tree-path witnesses are not injective")
        return keys[self.root], tuple(sorted((keys[u], keys[v]) for u, v in self.edges))

    def json(self):
        return {"root": self.root, "edges": self.edges, "leaves": dict(self.leaves)}


def _is_permutation(values: tuple[int, ...], n: int) -> bool:
    """Check the label range and uniqueness in linear array operations."""
    if len(values) != n:
        return False
    seen = [False] * n
    for value in values:
        if not isinstance(value, int) or value < 1 or value > n or seen[value - 1]:
            return False
        seen[value - 1] = True
    return True


def decode(word: Iterable[int], permutation: Iterable[int], d: int = 2) -> tuple[Network, dict[int, int]]:
    """Literal word -> DAG decoder, returning the continuation choice at free nodes."""
    word, permutation = tuple(word), tuple(permutation)
    q, k, pos = word_data(word, d)
    if not _is_permutation(permutation, q + 1):
        raise ValueError("incorrect leaf permutation")
    last = {pos[a][-1]: a for a in range(1, q + 1)}
    lengths = [0] + [len(pos[a]) for a in range(1, q + 1)]
    components, current = [[]], 0
    for p, a in enumerate(word):
        if p in last:
            current += 1
            components.append([])
            if lengths[a] == 2:
                continue  # the short component marker is not an actual vertex
        components[current].append(p + 1)
    leaves = []
    for c, block in enumerate(components):
        leaf = len(word) + c + 1
        block.append(leaf)
        leaves.append((leaf, permutation[c]))
    edges = [(0, components[0][0])]
    continuation = {}
    for block in components:
        for u, v in zip(block, block[1:]):
            edges.append((u, v))
            continuation[u] = v
    free = {}
    for p, a in enumerate(word):
        if p not in last:
            edges.append((p + 1, components[a][0]))
            if lengths[a] == 2:
                free[p + 1] = continuation[p + 1]
    network = Network(0, tuple(edges), tuple(leaves))
    return network, free


def encode(network: Network, free_choices: dict[int, int], d: int = 2) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Inverse decoder from a graph and its choices at free branching vertices."""
    network.validate(d)
    children, parents = network.adjacency()
    leaf_labels = dict(network.leaves)
    continuation, cross = {}, {}
    free_nodes = {v for v in children if len(children[v]) == 2 and
                  all(len(parents[w]) == 1 for w in children[v])}
    if set(free_choices) != free_nodes:
        raise ValueError("one continuation must be supplied at each free vertex")
    for v, kids in children.items():
        if not kids:
            continue
        if len(kids) == 1:
            continuation[v] = kids[0]
        else:
            if v in free_nodes:
                nxt = free_choices[v]
                if nxt not in kids:
                    raise ValueError("free continuation is not a child")
            else:
                nxt = next(w for w in kids if len(parents[w]) == 1)
            continuation[v] = nxt
            cross[v] = next(w for w in kids if w != nxt)
    starts = set(children) - set(continuation.values())
    paths, owner = {}, {}
    for start in starts:
        path, v = [], start
        while True:
            path.append(v)
            owner[v] = start
            if v not in continuation:
                break
            v = continuation[v]
        paths[start] = path
    if any(w not in starts for w in cross.values()):
        raise ValueError("cross edge does not enter a component")
    pending = {v: len(parents[v]) for v in starts}
    order, index = [network.root], {network.root: 0}
    for start in order:
        for v in paths[start]:
            if v in cross:
                target = cross[v]
                pending[target] -= 1
                if pending[target] == 0:
                    index[target] = len(order)
                    order.append(target)
    if len(order) != len(starts):
        raise ValueError("component queue stalled")
    word, permutation = [], []
    for i, start in enumerate(order):
        if i:
            word.append(i)
        for v in paths[start]:
            if v in cross:
                word.append(index[cross[v]])
        permutation.append(leaf_labels[paths[start][-1]])
    word_data(word, d)
    return tuple(word), tuple(permutation)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("--reticulations", "-k", type=int)
    parser.add_argument("--indegree", "-d", type=int, default=2)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--counts", action="store_true")
    args = parser.parse_args()
    counts = Counts(args.leaves, args.indegree, args.reticulations)
    if args.counts:
        print(json.dumps({k: counts.networks(k) for k in range(counts.cap + 1)}))
        return
    rng = random.Random(args.seed) if args.seed is not None else random.SystemRandom()
    for _ in range(args.samples):
        network = counts.sample(args.reticulations, rng.randrange) if args.reticulations is not None else counts.sample_any(randbelow=rng.randrange)
        network.validate(args.indegree)
        print(json.dumps(network.json(), separators=(",", ":")))


if __name__ == "__main__":
    main()
