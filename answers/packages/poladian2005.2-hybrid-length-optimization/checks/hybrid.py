"""Likelihood branch refinement inside an exact neighbor-joining history."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise
import json
from math import exp, log
from pathlib import Path


@dataclass(frozen=True)
class Edge:
    child: int
    parent: int
    mask: int
    length: F


@dataclass(frozen=True)
class Decoded:
    edges: tuple
    history: tuple
    scores: tuple


def decode(matrix, forced=None):
    """Use ordinary NJ with a deterministic lexicographic pair rule."""
    n = len(matrix)
    if n < 3 or any(len(row) != n for row in matrix):
        raise ValueError("a square matrix on at least three taxa is required")
    d = {(i, j): F(matrix[i][j]) for i in range(n) for j in range(n)}
    active = list(range(n))
    masks = {i: 1 << i for i in active}
    edges, history, scores = [], [], []
    for new in range(n, 2 * n - 3):
        m = len(active)
        rows = {i: sum(d[i, j] for j in active) for i in active}
        q = {(i, j): (m - 2) * d[i, j] - rows[i] - rows[j]
             for i, j in combinations(active, 2)}
        i, j = min(q, key=lambda p: (q[p], p)) if forced is None else forced[new - n]
        if (i, j) not in q:
            raise ValueError("forced history uses an unavailable active pair")
        scores.append(q)
        history.append((i, j))
        left = (d[i, j] + (rows[i] - rows[j]) / (m - 2)) / 2
        edges.extend([Edge(i, new, masks[i], left),
                      Edge(j, new, masks[j], d[i, j] - left)])
        active.remove(i)
        active.remove(j)
        for k in active:
            d[new, k] = d[k, new] = (d[i, k] + d[j, k] - d[i, j]) / 2
        d[new, new] = F(0)
        active.append(new)
        masks[new] = masks[i] | masks[j]
    center = 2 * n - 3
    for v in active:
        a, b = [k for k in active if k != v]
        edges.append(Edge(v, center, masks[v], (d[v, a] + d[v, b] - d[a, b]) / 2))
    return Decoded(tuple(edges), tuple(history), tuple(scores))


def cut(n, mask):
    side = tuple((mask >> i) & 1 for i in range(n))
    return tuple(tuple(a ^ b for b in side) for a in side)


def patristic(n, edges, lengths=None):
    if lengths is None:
        lengths = [e.length for e in edges]
    cuts = [cut(n, e.mask) for e in edges]
    return tuple(tuple(sum(length * c[i][j] for length, c in zip(lengths, cuts))
                       for j in range(n)) for i in range(n))


@dataclass
class Interval:
    lower: F
    upper: F
    lower_open: bool = False
    upper_open: bool = False

    def require(self, base, slope, strict):
        """Intersect with base + slope * shift >= 0, or > 0 when strict."""
        if slope == 0:
            if base < 0 or (strict and base == 0):
                raise ValueError("infeasible constant constraint")
            return
        threshold = -base / slope
        if slope > 0 and threshold >= self.lower:
            self.lower_open = strict or (threshold == self.lower and self.lower_open)
            self.lower = threshold
        if slope < 0 and threshold <= self.upper:
            self.upper_open = strict or (threshold == self.upper and self.upper_open)
            self.upper = threshold

    def contains(self, x):
        return ((x > self.lower or (x == self.lower and not self.lower_open))
                and (x < self.upper or (x == self.upper and not self.upper_open)))


def history_interval(matrix, decoded, edge, floor, ceiling):
    n = len(matrix)
    interval = Interval(floor - edge.length, ceiling - edge.length)
    left = {i for i in range(n) if edge.mask & (1 << i)}
    for i, j in combinations(range(n), 2):
        if (i in left) != (j in left):
            interval.require(F(matrix[i][j]), F(1), True)
    for step, (winner, base) in enumerate(zip(decoded.history, decoded.scores)):
        active_count = n - step
        right_count = active_count - len(left)
        if min(len(left), right_count) <= 1:
            # The cut is now a pendant shift, giving equal Q perturbations.
            break
        slopes = (-2 * len(left), -2, -2 * right_count)
        i, j = winner
        group = int(i in left) + int(j in left)
        assert group != 1
        for challenger, score in base.items():
            a, b = challenger
            other = int(a in left) + int(b in left)
            interval.require(score - base[winner], slopes[other] - slopes[group],
                             challenger < winner)
        if group == 2:
            left.difference_update(winner)
            left.add(n + step)
    return interval


def change(matrix, mask, shift):
    direction = cut(len(matrix), mask)
    return tuple(tuple(F(value) + shift * direction[i][j] for j, value in enumerate(row))
                 for i, row in enumerate(matrix))


def adjacency(edges):
    graph = {}
    for edge in edges:
        graph.setdefault(edge.child, []).append((edge.parent, edge.length))
        graph.setdefault(edge.parent, []).append((edge.child, edge.length))
    return graph


def conditional(graph, node, parent, pattern):
    if node < len(pattern):
        symbol = pattern[node]
        return [float(symbol in (k, -1)) for k in range(4)], 0.0
    likelihood = [1.0] * 4
    scale = 0.0
    for neighbor, length in graph[node]:
        if neighbor == parent:
            continue
        child, correction = conditional(graph, neighbor, node, pattern)
        scale += correction
        fidelity = exp(-4 * float(length) / 3)
        mean = sum(child) / 4
        for k in range(4):
            likelihood[k] *= mean + fidelity * (child[k] - mean)
    normalization = max(likelihood)
    return [value / normalization for value in likelihood], scale + log(normalization)


def coefficients(edges, edge, patterns):
    graph = adjacency(edges)
    result = []
    for pattern, multiplicity in patterns.items():
        a, a_scale = conditional(graph, edge.child, edge.parent, pattern)
        b, b_scale = conditional(graph, edge.parent, edge.child, pattern)
        intercept = sum(a) * sum(b) / 16
        slope = sum(x * y for x, y in zip(a, b)) / 4 - intercept
        result.append((intercept, slope, multiplicity, a_scale + b_scale))
    return result


def log_likelihood(edges, patterns):
    edge = edges[0]
    value = exp(-4 * float(edge.length) / 3)
    return sum(weight * (log(a + b * value) + scale) for a, b, weight, scale in
               coefficients(edges, edge, patterns))


def preferred_length(affine, lo, hi):
    """Numerical one-coordinate maximum on the closed comparison interval."""
    lower, upper = exp(-4 * float(hi) / 3), exp(-4 * float(lo) / 3)
    def derivative(x):
        return sum(weight * b / (a + b * x) for a, b, weight, _ in affine)
    if derivative(lower) <= 0:
        return hi
    if derivative(upper) >= 0:
        return lo
    for _ in range(45):
        mid = (lower + upper) / 2
        if derivative(mid) > 0:
            lower = mid
        else:
            upper = mid
    return F(-3 * log((lower + upper) / 2) / 4).limit_denominator(10**8)


def hybrid(matrix, patterns, floor=F(1, 10000), ceiling=F(8), sweeps=3,
           preserve_history=True):
    """Return the refined genotype, exact decoded lengths and numeric scores."""
    n = len(matrix)
    if (n < 3 or any(len(row) != n for row in matrix)
            or any(F(matrix[i][i]) != 0 for i in range(n))
            or any(F(matrix[i][j]) <= 0 or F(matrix[i][j]) != F(matrix[j][i])
                   for i, j in combinations(range(n), 2))):
        raise ValueError("a symmetric genotype with positive off-diagonal entries is required")
    if not (0 < floor < ceiling) or sweeps < 0:
        raise ValueError("invalid length box or sweep count")
    if not patterns or any(len(p) != n or set(p) - {-1, 0, 1, 2, 3} or w <= 0
                           for p, w in patterns.items()):
        raise ValueError("each pattern must have one DNA symbol per taxon")
    decoded = decode(matrix)
    if any(not floor <= e.length <= ceiling for e in decoded.edges):
        repaired = [min(ceiling, max(floor, abs(e.length))) for e in decoded.edges]
        matrix = patristic(n, decoded.edges, repaired)
        decoded = decode(matrix)
    scores = [log_likelihood(decoded.edges, patterns)]
    accepted = 0
    edge_masks = tuple(e.mask for e in decoded.edges)
    full = (1 << n) - 1
    for _ in range(sweeps):
        before = accepted
        for mask in edge_masks:
            edge = next(e for e in decoded.edges if e.mask in (mask, full ^ mask))
            affine = coefficients(decoded.edges, edge, patterns)
            if preserve_history:
                interval = history_interval(matrix, decoded, edge, floor, ceiling)
            else:
                interval = Interval(floor - edge.length, ceiling - edge.length)
            target = preferred_length(affine, edge.length + interval.lower,
                                      edge.length + interval.upper)
            shift = min(interval.upper, max(interval.lower, target - edge.length))
            if not interval.contains(shift):
                # An open endpoint has a supremum. Approach it from the current point.
                shift *= 1 - F(1, 10**6)
            if not shift or not interval.contains(shift):
                continue
            if preserve_history:
                next_matrix = change(matrix, edge.mask, shift)
            else:
                lengths = [e.length + shift if e == edge else e.length for e in decoded.edges]
                next_matrix = patristic(n, decoded.edges, lengths)
            next_tree = decode(next_matrix)
            next_score = log_likelihood(next_tree.edges, patterns)
            if next_score > scores[-1] + 1e-10:
                matrix, decoded = next_matrix, next_tree
                scores.append(next_score)
                accepted += 1
        if accepted == before:
            break
    return matrix, decoded, scores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with matrix and DNA sequences")
    parser.add_argument("--sweeps", type=int, default=3)
    parser.add_argument("--reencode", action="store_true", help="use a new additive genotype")
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=F)
    states = {symbol: i for i, symbol in enumerate("ACGT")}
    states["-"] = -1
    sequences = data["sequences"]
    if len(sequences) != len(data["matrix"]) or len({len(row) for row in sequences}) != 1:
        raise ValueError("expected equal-length sequences, one per taxon")
    patterns = Counter(tuple(states[s] for s in column) for column in zip(*sequences))
    matrix, result, scores = hybrid(data["matrix"], patterns, sweeps=args.sweeps,
                                    preserve_history=not args.reencode)
    assert all(a < b for a, b in pairwise(scores))
    print(json.dumps({"history": result.history, "scores": scores,
                      "edges": [{"split_mask": e.mask, "length": str(e.length)}
                                for e in result.edges],
                      "matrix": [list(map(str, row)) for row in matrix]}, indent=2))


if __name__ == "__main__":
    main()
