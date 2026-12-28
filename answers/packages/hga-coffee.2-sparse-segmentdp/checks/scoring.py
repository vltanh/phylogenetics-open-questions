"""Exact COFFEE scores and dense/sparse SegmentDP tracebacks."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm


Score = tuple[int, int]
Column = tuple[int, ...]
Alignment = tuple[Column, ...]


@dataclass
class Library:
    lengths: tuple[int, ...]
    weight: tuple[tuple[int, ...], ...]
    degree: tuple[int, ...]
    links: dict[tuple[int, int], dict[int, int]]

    @classmethod
    def build(cls, lengths, pairs):
        n = len(lengths)
        if n < 2 or any(type(length) is not int or length <= 0 for length in lengths):
            raise ValueError("Use at least two positive sequence lengths")
        weights = [[Fraction(0)] * n for _ in lengths]
        links = {}
        seen = set()
        for left, right, weight, matches in pairs:
            if not 0 <= left < right < n or (left, right) in seen:
                raise ValueError("Library requires unique increasing row pairs")
            seen.add((left, right))
            weights[left][right] = weights[right][left] = Fraction(weight)
            prev_a = prev_b = 0
            for a, b in matches:
                if not prev_a < a <= lengths[left] or not prev_b < b <= lengths[right]:
                    raise ValueError("Library correspondences must be in range and increasing")
                links.setdefault((left, a), {})[right] = b
                links.setdefault((right, b), {})[left] = a
                prev_a, prev_b = a, b
        if any(w < 0 for row in weights for w in row):
            raise ValueError("Library weights must be nonnegative")
        scale = lcm(*(w.denominator for row in weights for w in row))
        scaled = tuple(tuple(int(w * scale) for w in row) for row in weights)
        return cls(tuple(lengths), scaled, tuple(map(sum, scaled)), links)

    def column_score(self, column):
        present = [(row, pos) for row, pos in enumerate(column) if pos]
        denominator = sum(self.degree[row] for row, _ in present)
        numerator = 0
        for (i, a), (j, b) in combinations(present, 2):
            w = self.weight[i][j]
            denominator -= w
            if self.links.get((i, a), {}).get(j) == b:
                numerator += w
        return numerator, denominator

    def score(self, columns):
        numerator = denominator = 0
        for column in columns:
            n, d = self.column_score(column)
            numerator += n
            denominator += d
        return numerator, denominator

    def splice_score(self, incumbent, removed, inserted):
        minus = self.score(removed)
        plus = self.score(inserted)
        return incumbent[0] - minus[0] + plus[0], incumbent[1] - minus[1] + plus[1]


def fitness(score):
    n, d = score
    return Fraction(n, d) if d else Fraction(0)


def rows(columns):
    return tuple(zip(*columns))


def columns(rows):
    return tuple(c for c in zip(*rows) if any(c))


def validate(alignment, library):
    n = len(library.lengths)
    if any(len(c) != n or not any(c) for c in alignment):
        raise ValueError("Every column must have the expected number of rows and at least one residue")
    for row, size in zip(rows(alignment), library.lengths):
        if tuple(a for a in row if a) != tuple(range(1, size + 1)):
            raise ValueError("Every aligned row must preserve its original residue coordinates")
    if not alignment:
        raise ValueError("An alignment must have at least one column")


def profiles(segment, small_rows):
    left, right = [], []
    for column in segment:
        a = tuple(aa if i in small_rows else 0 for i, aa in enumerate(column))
        b = tuple(aa if i not in small_rows else 0 for i, aa in enumerate(column))
        if any(a):
            left.append(a)
        if any(b):
            right.append(b)
    return left, right


def dense_pairs(left, right, lookup):
    """Literal Eq. (2), with traceback priority up, left, diagonal."""
    m, n = len(left), len(right)
    table = [[0] * (n + 1) for _ in range(m + 1)]
    for i, a in enumerate(left, 1):
        for j, b in enumerate(right, 1):
            table[i][j] = max(table[i - 1][j], table[i][j - 1],
                              table[i - 1][j - 1] + lookup(a, b))
    i, j = m, n
    reverse = []
    while i or j:
        if i and table[i][j] == table[i - 1][j]:
            i -= 1
        elif j and table[i][j] == table[i][j - 1]:
            j -= 1
        else:
            reverse.append((i - 1, j - 1))
            i, j = i - 1, j - 1
    return table[m][n], tuple(reversed(reverse))


@dataclass(frozen=True)
class Record:
    score: int
    i: int
    j: int
    prior: int

    @property
    def priority(self):
        return self.score, -self.i, -self.j


def sparse_pairs(right_width, weights):
    """Strict chain DP in O(P log(W+1)), P is the count of positive cells."""
    by_row = {}
    for (i, j), weight in sorted(weights.items()):
        if weight > 0:
            by_row.setdefault(i, []).append((j, weight))
    records = [Record(0, -1, -1, 0)]
    best = [0] * (right_width + 1)

    def prefix(stop):
        winner = 0
        while stop:
            candidate = best[stop]
            if records[winner].priority < records[candidate].priority:
                winner = candidate
            stop -= stop & -stop
        return winner

    def update(index, candidate):
        while index <= right_width:
            if records[best[index]].priority < records[candidate].priority:
                best[index] = candidate
            index += index & -index

    for i, entries in by_row.items():
        first = len(records)
        for j, weight in entries:
            predecessor = prefix(j)
            records.append(Record(records[predecessor].score + weight, i, j, predecessor))
        for index in range(first, len(records)):
            update(records[index].j + 1, index)
    winner = prefix(right_width)
    score = records[winner].score
    reverse = []
    while winner:
        record = records[winner]
        reverse.append((record.i, record.j))
        winner = record.prior
    return score, tuple(reversed(reverse))


def projected_library_cells(left, right, links):
    projected = {(row, value): j for j, column in enumerate(right)
                 for row, value in enumerate(column) if value}
    cells = Counter()
    for i, column in enumerate(left):
        for row, value in enumerate(column):
            if not value:
                continue
            for other_row, target in links.get((row, value), {}).items():
                j = projected.get((other_row, target))
                if j is not None:
                    cells[i, j] += 1
    return cells


def combine_profiles(left, right, match_pairs):
    x, y = 0, 0
    result = []
    for i, j in match_pairs:
        result.extend(right[y:j])
        result.extend(left[x:i])
        result.append(tuple(a or b for a, b in zip(left[i], right[j])))
        x, y = i + 1, j + 1
    result.extend(right[y:])
    result.extend(left[x:])
    return tuple(result)


def segment_dp(segment, small_rows, library, sparse):
    left, right = profiles(segment, small_rows)
    if sparse:
        score, pairs = sparse_pairs(len(right), projected_library_cells(left, right, library.links))
    else:
        def lookup(a, b):
            return sum(library.links.get((i, p), {}).get(j) == q
                       for i, p in enumerate(a) if p for j, q in enumerate(b) if q)
        score, pairs = dense_pairs(left, right, lookup)
    return score, combine_profiles(left, right, pairs)
