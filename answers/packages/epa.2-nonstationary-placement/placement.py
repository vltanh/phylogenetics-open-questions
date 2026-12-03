"""Reference implementation using exact rational determinant scores."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import isqrt


Edge = tuple[int, int]
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PAIRS = tuple(combinations(range(4), 2))


def edge(u, v):
    return (u, v) if u < v else (v, u)


def adjacency(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    return adj


def traversal(adj):
    root = next(iter(adj))
    parent = {root: None}
    order = [root]
    for v in order:
        for child in adj[v]:
            if child == parent[v]:
                continue
            if child in parent:
                raise ValueError("The reference has a cycle")
            parent[child] = v
            order.append(child)
    if len(order) != len(adj):
        raise ValueError("The reference must be connected")
    return parent, order


def representatives(adj):
    parent, order = traversal(adj)
    below = {}
    for v in reversed(order):
        choices = [below[c] for c in adj[v] if c != parent[v]]
        if len(adj[v]) == 1:
            choices.append(v)
        below[v] = min(choices)
    directions = {}
    above = {}
    for v in order:
        for c in adj[v]:
            if c == parent[v]:
                continue
            options = [below[w] for w in adj[v] if w not in (c, parent[v])]
            if parent[v] is not None:
                options.append(above[v])
            if len(adj[v]) == 1:
                options.append(v)
            above[c] = min(options)
            directions[v, c] = below[c]
            directions[c, v] = above[c]
    return directions


@dataclass(frozen=True)
class Candidate:
    size: int
    single: Edge | None = None
    panel: tuple[int, ...] = ()
    children: tuple[Candidate | None, ...] = ()

    def edges(self):
        if self.single is not None:
            yield self.single
            return
        for child in self.children:
            if child is not None:
                yield from child.edges()


def build_index(edges):
    """Index a labelled, unrooted binary reference and choose fixed leaf panels."""
    edges = sorted(edge(u, v) for u, v in edges)
    adj = adjacency(edges)
    if len(adj) < 4 or any(len(neighbors) not in (1, 3) for neighbors in adj.values()):
        raise ValueError("Expected an unrooted binary reference with at least three leaves")
    tips = representatives(adj)

    def build(group):
        size = len(group)
        if size == 1:
            return Candidate(1, single=group[0])
        local = adjacency(group)
        parent, order = traversal(local)
        below = {}
        for v in reversed(order):
            below[v] = sum(1 + below[w] for w in local[v] if w != parent[v])

        half = (size + 1) // 2
        center = min(
            v
            for v in order
            if size - below[v] <= half
            and all(1 + below[w] <= half for w in local[v] if w != parent[v])
        )
        children = []
        panel = []
        for neighbor in sorted(adj[center]):
            panel.append(tips[center, neighbor])
            if neighbor not in local[center]:
                children.append(None)
                continue
            stack = [(center, neighbor)]
            branch = []
            while stack:
                u, v = stack.pop()
                branch.append(edge(u, v))
                stack.extend((v, w) for w in local[v] if w != u)
            children.append(build(branch))

        return Candidate(size, panel=tuple(panel), children=tuple(children))

    return build(edges)


def determinant(matrix):
    work = [list(map(Fraction, row)) for row in matrix]
    result = Fraction(1)
    for j in range(len(work)):
        pivot = next((i for i in range(j, len(work)) if work[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            work[pivot], work[j] = work[j], work[pivot]
            result = -result
        scale = work[j][j]
        result *= scale
        for i in range(j + 1, len(work)):
            multiplier = work[i][j] / scale
            for c in range(j + 1, len(work)):
                work[i][c] -= multiplier * work[j][c]
    return result


def scaled_det(matrix):
    k = len(matrix)
    return k**k * abs(determinant(matrix))


def radius(k, length, height, alpha, corruptions):
    """Upper dyadic approximation to the scaled determinant confidence radius."""
    ratio = Fraction(6 * height) / alpha
    power = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
    if (ratio.denominator << power) < ratio.numerator:
        power += 1
    scale = 2**20
    target = 2 * (k*k + power) * scale*scale
    square = (target + length - 1) // length
    value = isqrt(square)
    if value*value < square:
        value += 1
    eta = Fraction(value, scale) + Fraction(2 * corruptions, length)
    return eta * Fraction(k**k, (k-1)**(k-1))


def observed_scores(rows, k, rho):
    entries = {}
    length = len(rows[0])
    for i, j in PAIRS:
        count = [[0] * k for _ in range(k)]
        for a, b in zip(rows[i], rows[j], strict=True):
            count[a][b] += 1
        value = scaled_det(count) / length**k
        entries[i, j] = (value, max(Fraction(0), value - rho), min(Fraction(1), value + rho))
    return [
        tuple(u * v for u, v in zip(entries[first], entries[second], strict=True))
        for first, second in SPLITS
    ]


def place(index, read, reference, k, alpha=Fraction(1, 20), corruptions=0, greedy=False):
    """Return a Candidate. The caller supplies common, fully observed masked columns."""
    if k < 2 or not read or not 0 < alpha < 1 or not 0 <= corruptions <= len(read):
        raise ValueError("Invalid alphabet, read length, confidence level or corruption budget")
    alpha = Fraction(alpha)
    height = (index.size - 1).bit_length()
    rho = radius(k, len(read), height, alpha, corruptions)
    current = index
    while current.single is None:
        rows = [read] + [reference[tip] for tip in current.panel]
        scores = observed_scores(rows, k, rho)
        active = [i for i, child in enumerate(current.children) if child is not None]
        if greedy:
            winner = max(active, key=lambda i: scores[i][0])
        else:
            winner = next(
                (i for i in active if all(scores[i][1] > scores[j][2] for j in active if j != i)),
                None,
            )
            if winner is None:
                break
        current = current.children[winner]
    return current
