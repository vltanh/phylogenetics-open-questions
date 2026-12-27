#!/usr/bin/env python3
"""Snapshot gap-block patches and exact fixed-library EGMA score caching."""

from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

GAP = -1


@dataclass(frozen=True)
class Move:
    rows: tuple[int, ...]
    lo: int
    hi: int
    width: int
    gap_on_left: bool

    def read_interval(self, columns):
        return max(0, self.lo - 1), min(columns, self.hi + 1)

    def patch(self, matrix, radius):
        columns = len(matrix[0])
        if (not self.rows or len(set(self.rows)) != len(self.rows)
                or not 0 <= self.lo < self.lo + self.width < self.hi <= columns):
            raise ValueError("invalid rectangle")
        writes = {}
        for r in self.rows:
            row = matrix[r]
            window = row[self.lo:self.hi]
            if self.gap_on_left:
                gaps, between = window[:self.width], window[self.width:]
                destination_inside = self.hi < columns and row[self.hi-1] == row[self.hi] == GAP
                updated = between + gaps
            else:
                between, gaps = window[:-self.width], window[-self.width:]
                destination_inside = self.lo > 0 and row[self.lo-1] == row[self.lo] == GAP
                updated = gaps + between
            if destination_inside or any(x != GAP for x in gaps):
                return None
            if not 0 < sum(x != GAP for x in between) <= radius:
                return None
            for c, (old, new) in enumerate(zip(window, updated), self.lo):
                if old != new:
                    writes[r, c] = new
        return writes


def pair_score(library, i, j, x, y):
    if x == GAP or y == GAP:
        return 0
    if i > j:
        i, j, x, y = j, i, y, x
    weight, matches = library[i, j]
    return weight if (x, y) in matches else 0


def numerator(matrix, library):
    return sum(pair_score(library, i, j, x, y)
               for i, j in combinations(range(len(matrix)), 2)
               for x, y in zip(matrix[i], matrix[j]))


def delta(matrix, library, patch):
    result = 0
    for (r, c), new in patch.items():
        for s in range(len(matrix)):
            if s == r or (s < r and (s, c) in patch):
                continue
            old_s = matrix[s][c]
            new_s = patch.get((s, c), old_s)
            result += (pair_score(library, r, s, new, new_s)
                       - pair_score(library, r, s, matrix[r][c], old_s))
    return result


def interaction(library, i, j, old_i, old_j, new_i, new_j):
    return (pair_score(library, i, j, new_i, new_j)
            - pair_score(library, i, j, new_i, old_j)
            - pair_score(library, i, j, old_i, new_j)
            + pair_score(library, i, j, old_i, old_j))


def merge_patches(patches):
    merged = {}
    for patch in patches:
        if merged.keys() & patch.keys():
            raise ValueError("overlapping writes")
        merged.update(patch)
    return merged


def apply(matrix, patch):
    updated = [list(row) for row in matrix]
    for (r, c), value in patch.items():
        updated[r][c] = value
    return tuple(tuple(row) for row in updated)


def strict_improvement(base, gain, length, next_length):
    if length <= 0 or next_length <= 0:
        raise ValueError("positive lengths required")
    return length * gain > base * (next_length - length)


def interval_plan(windows):
    ordered = sorted(windows, key=lambda item: (item[1], item[0], item[2]))
    ends = [item[1] for item in ordered]
    prev = [bisect_right(ends, lo, 0, j) for j, (lo, _, _) in enumerate(ordered)]
    return [idx for _, _, idx in ordered], prev


def best_planned_intervals(plan, gains):
    ordered, prev = plan
    best = [0]
    take = [False] * len(ordered)
    for j, idx in enumerate(ordered):
        with_this = best[prev[j]] + gains.get(idx, 0)
        take[j] = with_this > best[-1]
        best.append(max(with_this, best[-1]))
    chosen = []
    cursor = len(ordered)
    while cursor:
        j = cursor - 1
        if take[j]:
            chosen.append(ordered[j])
            cursor = prev[j]
        else:
            cursor -= 1
    return best[-1], tuple(reversed(chosen))


def best_intervals(intervals):
    """Get a maximum gain and IDs for pairwise disjoint half-open windows."""
    plan = interval_plan((lo, hi, idx) for lo, hi, _, idx in intervals)
    return best_planned_intervals(plan, {idx: gain for _, _, gain, idx in intervals})


class GainCache:
    """Retain a supplied candidate menu, including currently inactive moves."""

    def __init__(self, matrix, library, moves, radius=40):
        self.matrix = [list(row) for row in matrix]
        self.library = library
        self.moves = tuple(moves)
        self.radius = radius
        self.columns = len(matrix[0])
        self.value = numerator(matrix, library)
        self.by_read_cell = defaultdict(set)
        self.by_write_column = defaultdict(dict)
        self.plan = interval_plan((*move.read_interval(self.columns), idx)
                                  for idx, move in enumerate(self.moves))
        self.patches = {}
        self.gains = {}
        for idx, move in enumerate(self.moves):
            lo, hi = move.read_interval(self.columns)
            for r in move.rows:
                for c in range(lo, hi):
                    self.by_read_cell[r, c].add(idx)
            self.refresh(idx)

    def refresh(self, idx):
        old = self.patches.pop(idx, None)
        if old is not None:
            self.gains.pop(idx)
            for r, c in old:
                del self.by_write_column[c][idx, r]
        patch = self.moves[idx].patch(self.matrix, self.radius)
        if patch is not None:
            self.patches[idx] = patch
            self.gains[idx] = delta(self.matrix, self.library, patch)
            for (r, c), value in patch.items():
                self.by_write_column[c][idx, r] = value

    def interval_batch(self):
        # The guard hull provides legal sequential replay as well as additive gains.
        return best_planned_intervals(self.plan, self.gains)

    def commit(self, selected):
        selected = tuple(selected)
        patches = [self.patches[idx] for idx in selected]
        touched = set()
        for idx in selected:
            move = self.moves[idx]
            region = {(r, c) for r in move.rows for c in range(move.lo, move.hi)}
            if not touched.isdisjoint(region):
                raise ValueError("rotations overlap on a row")
            touched.update(region)
        patch = merge_patches(patches)
        dirty = set()
        for cell in patch:
            dirty.update(self.by_read_cell.get(cell, ()))

        inspections = 0
        active_old = len(self.gains)
        for (r, c), val_r in patch.items():
            old_r = self.matrix[r][c]
            for (idx, s), val_s in self.by_write_column.get(c, {}).items():
                if idx not in dirty:
                    self.gains[idx] += interaction(self.library, s, r,
                                                   self.matrix[s][c], old_r,
                                                   val_s, val_r)
                    inspections += 1

        actual = delta(self.matrix, self.library, patch)
        self.value += actual
        for (r, c), value in patch.items():
            self.matrix[r][c] = value
        for idx in sorted(dirty):
            self.refresh(idx)
        return actual, {
            "candidate_specs": len(self.moves),
            "formerly_active": active_old,
            "rebuilt": len(dirty),
            "mixed_terms": inspections,
        }
