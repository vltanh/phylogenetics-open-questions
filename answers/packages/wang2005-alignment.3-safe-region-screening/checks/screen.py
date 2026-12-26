#!/usr/bin/env python3
"""Exact local screening for a shared EGMA gap-block rotation."""

from bisect import bisect_left
from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

GAP = -1


@dataclass(frozen=True)
class Rotation:
    lo: int
    hi: int
    width: int
    gap_on_left: bool

    @property
    def body(self):
        if self.gap_on_left:
            return self.lo+self.width, self.hi
        return self.lo, self.hi-self.width

    @property
    def shift(self):
        return -self.width if self.gap_on_left else self.width

    def eligible(self, matrix, radius=None):
        lo, hi = self.body
        if not 0 <= self.lo <= lo < hi <= self.hi <= len(matrix[0]) or self.width < 1:
            raise ValueError("invalid common rotation")
        source = (self.lo, lo) if self.gap_on_left else (hi, self.hi)
        found = set()
        for i, row in enumerate(matrix):
            if any(x != GAP for x in row[source[0]:source[1]]):
                continue
            occupied = sum(x != GAP for x in row[lo:hi])
            if occupied and (radius is None or occupied <= radius):
                found.add(i)
        return found

    def apply(self, matrix, selected):
        updated = list(matrix)
        lo, hi = self.body
        for i in selected:
            row = matrix[i]
            if self.gap_on_left:
                moved = row[lo:hi] + row[self.lo:lo]
            else:
                moved = row[hi:self.hi] + row[lo:hi]
            updated[i] = row[:self.lo] + moved + row[self.hi:]
        return tuple(updated)


class DisplacementIndex:
    def __init__(self, matrix, library):
        self.pos = [{x: c for c, x in enumerate(row) if x != GAP} for row in matrix]
        self.library = library
        self.buckets = defaultdict(list)
        for (i, j), (_, support) in library.items():
            for x, y in sorted(support):
                p, q = self.pos[i][x], self.pos[j][y]
                self.buckets[i, j, p-q].append(p)
                self.buckets[j, i, q-p].append(q)

    def count(self, i, j, lo, hi, signed_offset):
        positions = self.buckets.get((i, j, signed_offset), ())
        return bisect_left(positions, hi) - bisect_left(positions, lo)

    def coefficients(self, rotation, eligible):
        k = len(self.pos)
        lo, hi = rotation.body
        matrix = [[0] * k for _ in range(k)]
        for i in eligible:
            for j in range(k):
                if i == j:
                    continue
                pair = (i, j) if i < j else (j, i)
                weight, _ = self.library[pair]
                matrix[i][j] = weight * (
                    self.count(i, j, lo, hi, -rotation.shift) -
                    self.count(i, j, lo, hi, 0))
        return matrix


def directed_gain(coefficients, selected):
    return sum(a for i, row in enumerate(coefficients) if i in selected
               for j, a in enumerate(row) if j not in selected)


def max_flow(residual, source, sink):
    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return flow, set(parent)
        route = []
        v = sink
        while v != source:
            u = parent[v]
            route.append((u, v))
            v = u
        push = min(residual[u][v] for u, v in route)
        for u, v in route:
            residual[u][v] -= push
            residual[v][u] += push
        flow += push


def cut_bound(coefficients, fixed, allow_upper=False, flips=frozenset()):
    """Exact value for regular pairs, or a safe bound using capped positive pairs."""
    k = len(coefficients)
    source, sink = k, k+1
    residual = [defaultdict(int) for _ in range(k+2)]

    def edge(i, j, c):
        residual[i][j] += c
        residual[j].setdefault(i, 0)

    linear = [0] * k
    constant = 0
    for i, j in combinations(range(k), 2):
        a, b = coefficients[i][j], coefficients[j][i]
        if i in fixed and j in fixed:
            x, y = fixed[i], fixed[j]
            constant += 2 * (a*x*(1-y) + b*y*(1-x))
        elif i in fixed:
            constant += 2*a*fixed[i]
            linear[j] += 2*(b*(1-fixed[i]) - a*fixed[i])
        elif j in fixed:
            constant += 2*b*fixed[j]
            linear[i] += 2*(a*(1-fixed[j]) - b*fixed[j])
        else:
            linear[i] += a-b
            linear[j] += b-a
            pair = a+b
            if (i in flips) != (j in flips):
                constant += pair
                pair = -pair
            if pair > 0:
                if not allow_upper:
                    raise ValueError("positive pair sum among free rows")
                constant += pair
            elif pair < 0:
                edge(i, j, -pair)
                edge(j, i, -pair)
    for i, value in enumerate(linear):
        if i in flips:
            constant += value
            value = -value
        if value > 0:
            edge(source, i, value)
            constant += value
        elif value < 0:
            edge(i, sink, -value)
    flow, side = max_flow(residual, source, sink)
    chosen = {i for i, bit in fixed.items() if bit == 1}
    chosen.update(i for i in range(k) if i not in fixed and (i in side) != (i in flips))
    return Fraction(constant - flow) / 2, frozenset(chosen)


def balanced_flips(coefficients, fixed):
    free = [i for i in range(len(coefficients)) if i not in fixed]
    parity = {}
    for root in free:
        if root in parity:
            continue
        parity[root] = False
        queue = [root]
        for i in queue:
            for j in free:
                weight = coefficients[i][j] + coefficients[j][i]
                if i == j or weight == 0:
                    continue
                expected = parity[i] != (weight > 0)
                if j in parity:
                    if parity[j] != expected:
                        return None
                else:
                    parity[j] = expected
                    queue.append(j)
    return frozenset(i for i, flip in parity.items() if flip)


def sharp_or_upper(coefficients, fixed):
    flips = balanced_flips(coefficients, fixed)
    if flips is None:
        return cut_bound(coefficients, fixed, allow_upper=True)
    return cut_bound(coefficients, fixed, flips=flips)


def exact_best(coefficients, fixed):
    flips = balanced_flips(coefficients, fixed)
    if flips is not None:
        return cut_bound(coefficients, fixed, flips=flips)
    free = [i for i in range(len(coefficients)) if i not in fixed]
    cover = set()
    for i, j in combinations(free, 2):
        if i not in cover and j not in cover and coefficients[i][j]+coefficients[j][i] > 0:
            cover.update([i, j])
    order = sorted(cover)
    best = None
    for bits in product((0, 1), repeat=len(order)):
        value, picked = cut_bound(coefficients, fixed | dict(zip(order, bits)))
        if best is None or value > best[0]:
            best = value, picked
    return best


def guarded_pairs(matrix, library, region, body):
    lo, hi = max(region[0], body[0]), min(region[1], body[1])
    for (i, j), (weight, support) in library.items():
        if weight > 0 and any((matrix[i][c], matrix[j][c]) in support for c in range(lo, hi)):
            yield i, j


def add_fixed(fixed, i, bit):
    if fixed.get(i, bit) != bit:
        return None
    return fixed | {i: bit}


def length_cases(matrix, rotation, eligible, fixed, trim):
    columns = len(matrix[0])
    if not trim:
        yield columns, fixed
        return
    lo, hi = rotation.body
    endpoints = []
    for i, row in enumerate(matrix):
        occupied = max((j+1 for j, x in enumerate(row) if x != GAP), default=0)
        after = occupied
        if i in eligible and lo < occupied <= hi:
            after += rotation.shift
        endpoints.append((occupied, after))
    widths = sorted({length for pair in endpoints for length in pair if length > 0})
    for length in widths:
        allowed = fixed.copy()
        for i, pair in enumerate(endpoints):
            allowed_states = [b for b in (0, 1)
                              if pair[b] <= length and allowed.get(i, b) == b]
            if not allowed_states:
                break
            if len(allowed_states) == 1:
                allowed[i] = allowed_states[0]
        else:
            if any(endpoints[i][bit] == length for i, bit in allowed.items()):
                yield length, allowed
            else:
                for i, pair in enumerate(endpoints):
                    if i not in allowed:
                        for bit, right in enumerate(pair):
                            if right == length:
                                yield length, allowed | {i: bit}


@dataclass(frozen=True)
class ScreenResult:
    margin: Fraction
    gain: Fraction
    length: int
    rows: frozenset[int]


def best_damage(matrix, library, index, rotation, region, numerator, radius=None, trim=False):
    """Optimize the improvement margin over subsets that break a supported regional pair."""
    eligible = rotation.eligible(matrix, radius)
    coefficients = index.coefficients(rotation, eligible)
    off = {i: 0 for i in range(len(matrix)) if i not in eligible}
    columns = len(matrix[0])
    best = None
    for i, j in guarded_pairs(matrix, library, region, rotation.body):
        for moving, steady in [(i, j), (j, i)]:
            if moving not in eligible:
                continue
            fixed = off | {moving: 1, steady: 0}
            for length, choices in length_cases(matrix, rotation, eligible, fixed, trim):
                gain, rows = exact_best(coefficients, choices)
                margin = columns*gain - numerator*(length-columns)
                if best is None or margin > best.margin:
                    best = ScreenResult(margin, gain, length, rows)
    return best


def certify_no_improving_damage(matrix, library, index, rotation, region, radius=None):
    """Return a sufficient fixed-width certificate using only polynomial-size cuts."""
    eligible = rotation.eligible(matrix, radius)
    coefficients = index.coefficients(rotation, eligible)
    off = {i: 0 for i in range(len(matrix)) if i not in eligible}
    bound, _ = sharp_or_upper(coefficients, off)
    if bound <= 0:
        return True
    for i, j in guarded_pairs(matrix, library, region, rotation.body):
        for moving, steady in [(i, j), (j, i)]:
            if moving in eligible:
                bound, _ = sharp_or_upper(coefficients, off | {moving: 1, steady: 0})
                if bound > 0:
                    return False
    return True
