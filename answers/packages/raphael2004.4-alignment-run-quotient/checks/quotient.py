"""Compact occurrence-labelled quotient of positional alignment runs."""

from array import array
from bisect import bisect_right
from collections import deque
from dataclasses import dataclass
from itertools import accumulate
from math import gcd


@dataclass(frozen=True)
class Run:
    row: int
    start: int
    target: int
    target_start: int
    length: int
    reverse: bool = False

    def sides(self):
        left = (self.start, self.start + self.length, self.target, self.target_start)
        right = (self.target_start, self.target_start + self.length, self.row, self.start)
        return (self.row, left), (self.target, right)


def validate(lengths, runs):
    if any(n < 0 for n in lengths):
        raise ValueError("sequence lengths must be nonnegative")
    for run in runs:
        if run.length <= 0:
            raise ValueError("each run must contain a residue pair")
        for row, (start, end, _, _) in run.sides():
            if not (0 <= row < len(lengths) and 0 <= start < end <= lengths[row]):
                raise ValueError("run leaves its row")


class IntervalIndex:
    """Static interval stabbing index, including both cut endpoints."""

    def __init__(self, records):
        self.left = self.right = None
        self.low = self.high = ()
        if records:
            middle = sorted(entry[0] for entry in records)[len(records) // 2]
            before, crossing, after = [], [], []
            for record in records:
                a, b, *_ = record
                if b < middle:
                    before.append(record)
                elif a > middle:
                    after.append(record)
                else:
                    crossing.append(record)
            self.middle = middle
            self.low = tuple(sorted(crossing, key=lambda item: item[0]))
            self.high = tuple(sorted(crossing, key=lambda item: item[1], reverse=True))
            if before:
                self.left = IntervalIndex(before)
            if after:
                self.right = IntervalIndex(after)

    def covering(self, cut):
        node = self
        while node is not None and node.low:
            if cut <= node.middle:
                for entry in node.low:
                    if entry[0] > cut:
                        break
                    yield entry
                node = node.left if cut < node.middle else None
            else:
                for entry in node.high:
                    if entry[1] < cut:
                        break
                    yield entry
                node = node.right


class TileLimit(Exception):
    """Switch to packed storage before the propagated partition grows further."""


def cut_closure(lengths, runs, cut_limit=None):
    cut_sets = [{0, n} for n in lengths]
    count = sum(map(len, cut_sets))
    if cut_limit is not None and count > cut_limit:
        raise TileLimit
    records = [[] for _ in lengths]
    for run in runs:
        for row, entry in run.sides():
            records[row].append((*entry, run.reverse))
            for endpoint in entry[:2]:
                if endpoint not in cut_sets[row]:
                    if cut_limit is not None and count == cut_limit:
                        raise TileLimit
                    cut_sets[row].add(endpoint)
                    count += 1
    pending = deque((i, c) for i, cuts in enumerate(cut_sets) for c in cuts)
    indexes = [IntervalIndex(row) for row in records]
    del records
    while pending:
        row, cut = pending.popleft()
        for low, high, other, start, reverse in indexes[row].covering(cut):
            mapped = start + (high - cut if reverse else cut - low)
            if mapped not in cut_sets[other]:
                if cut_limit is not None and count == cut_limit:
                    raise TileLimit
                cut_sets[other].add(mapped)
                pending.append((other, mapped))
                count += 1
    return tuple(tuple(sorted(cuts)) for cuts in cut_sets)


class SignedSets:
    """Disjoint sets with orientation parity and a reversal flag per root."""

    def __init__(self, size):
        self.parents = list(range(size))
        self.rank = bytearray(size)
        self.flip = bytearray(size)
        self.twist = bytearray(size)

    def find(self, x):
        if self.parents[x] != x:
            root, orientation = self.find(self.parents[x])
            self.parents[x] = root
            self.flip[x] ^= orientation
        return self.parents[x], self.flip[x]

    def glue(self, x, y, reverse):
        a, oa = self.find(x)
        b, ob = self.find(y)
        needed = oa ^ ob ^ reverse
        if a == b:
            self.twist[a] |= needed
            return
        if self.rank[a] < self.rank[b]:
            a, b = b, a
        self.parents[b] = a
        self.flip[b] = needed
        self.twist[a] |= self.twist[b]
        if self.rank[a] == self.rank[b]:
            self.rank[a] += 1


class OccurrenceGraph:
    """Vertex identifiers are the first residue in concatenation order."""

    def __init__(self, lengths):
        self.lengths = tuple(lengths)
        self.bases = tuple(accumulate((0, *self.lengths)))

    def row_labels(self, row):
        return (self.label(row, i) for i in range(self.lengths[row]))

    def edge_occurrences(self):
        """Yield row, coordinate, tail, head and length, including zero-length ends."""
        for row, n in enumerate(self.lengths):
            if not n:
                continue
            labels = iter(self.row_labels(row))
            left = next(labels)
            yield row, -1, -(2*row+1), left, 0
            for at, right in enumerate(labels):
                yield row, at, left, right, 1
                left = right
            yield row, n-1, left, -(2*row+2), 0


class TiledGraph(OccurrenceGraph):
    def __init__(self, lengths, runs, cut_limit=None):
        super().__init__(lengths)
        runs = tuple(runs)
        validate(self.lengths, runs)
        self.cuts = cut_closure(self.lengths, runs, cut_limit)
        self.starts = tuple(accumulate((0, *(len(row)-1 for row in self.cuts))))
        self.tiles = tuple(
            (row, left, right)
            for row, cuts in enumerate(self.cuts) for left, right in zip(cuts, cuts[1:])
        )
        sets = SignedSets(len(self.tiles))
        for run in runs:
            cuts = self.cuts[run.row]
            a = bisect_right(cuts, run.start) - 1
            while cuts[a] < run.start + run.length:
                offset = cuts[a] - run.start
                length = cuts[a+1] - cuts[a]
                shift = run.length - offset - length if run.reverse else offset
                b = bisect_right(self.cuts[run.target], run.target_start + shift) - 1
                sets.glue(self.starts[run.row]+a, self.starts[run.target]+b, run.reverse)
                a += 1
        members = {}
        self.ref = [None] * len(self.tiles)
        for i in range(len(self.tiles)):
            root, flip = sets.find(i)
            group = members.setdefault(root, [])
            if not group:
                group.append((i, flip))
                anchor = i
            else:
                anchor = group[0][0]
                group.append((i, flip))
            self.ref[i] = anchor, flip ^ group[0][1], sets.twist[root]
        self.members = {group[0][0]: tuple(i for i, _ in group)
                        for group in members.values()}

    def tile(self, row, at):
        return self.starts[row] + bisect_right(self.cuts[row], at) - 1

    def label(self, row, at):
        tile = self.tile(row, at)
        _, start, end = self.tiles[tile]
        anchor, flip, twist = self.ref[tile]
        last = end - start - 1
        offset = at - start
        if flip:
            offset = last - offset
        if twist:
            offset = min(offset, last - offset)
        ref_row, ref_start, _ = self.tiles[anchor]
        return self.bases[ref_row] + ref_start + offset

    def row_labels(self, row):
        for tile in range(self.starts[row], self.starts[row + 1]):
            _, start, end = self.tiles[tile]
            anchor, flip, twist = self.ref[tile]
            ref_row, ref_start, _ = self.tiles[anchor]
            base = self.bases[ref_row] + ref_start
            last = end - start - 1
            offsets = range(last, -1, -1) if flip else range(last + 1)
            for offset in offsets:
                yield base + (min(offset, last-offset) if twist else offset)

    def occurrences(self, label):
        row = bisect_right(self.bases, label) - 1
        at = label - self.bases[row]
        anchor = self.tile(row, at)
        _, start, end = self.tiles[anchor]
        offset = at - start
        last = end - start - 1
        for tile in self.members[anchor]:
            tile_row, tile_start, _ = self.tiles[tile]
            _, flip, twist = self.ref[tile]
            pos = last - offset if flip else offset
            hits = (pos, last-pos) if twist and 2*pos != last else (pos,)
            for hit in sorted(hits):
                yield tile_row, tile_start + hit

    def outgoing(self, label):
        if label < 0:
            if (-label) % 2 == 1:
                row = (-label-1) // 2
                if self.lengths[row]:
                    yield row, -1, label, self.label(row, 0), 0
            return
        for row, pos in self.occurrences(label):
            if pos + 1 < self.lengths[row]:
                yield row, pos, label, self.label(row, pos + 1), 1
            else:
                yield row, pos, label, -(2*row+2), 0


class PackedGraph(OccurrenceGraph):
    """Linear fallback using one signed coordinate array and one byte per residue."""

    def __init__(self, lengths, runs):
        super().__init__(lengths)
        runs = tuple(runs)
        validate(self.lengths, runs)
        total = self.bases[-1]
        code = "i" if array("i").itemsize == 4 and total <= 2**31 else "q"
        parent = array(code, range(total))
        rank = bytearray(total)

        def root(i):
            while parent[i] >= 0 and parent[i] != i:
                i = parent[i]
            return i

        def root_with_compression(i):
            found = root(i)
            while i != found and parent[i] >= 0:
                next_pos = parent[i]
                parent[i] = found
                i = next_pos
            return found

        for run in runs:
            left = self.bases[run.row] + run.start
            right = self.bases[run.target] + run.target_start
            for offset in range(run.length):
                opposite = run.length - 1 - offset if run.reverse else offset
                a = root_with_compression(left + offset)
                b = root_with_compression(right + opposite)
                if a == b:
                    continue
                if rank[a] < rank[b]:
                    a, b = b, a
                parent[b] = a
                if rank[a] == rank[b]:
                    rank[a] += 1
        del rank
        for i in range(total):
            r = root_with_compression(i)
            if parent[r] >= 0:
                parent[r] = -i - 1
            parent[i] = parent[r]
        self.labels = parent

    def label(self, row, at):
        return -self.labels[self.bases[row] + at] - 1


class PeriodicGraph(OccurrenceGraph):
    """Full-span shift runs on a single row, all shifts at most half its length."""

    def __init__(self, lengths, period):
        super().__init__(lengths)
        self.period = period

    def label(self, row, at):
        return at % self.period


def build(lengths, runs, cut_limit=None):
    lengths, runs = tuple(lengths), tuple(runs)
    validate(lengths, runs)
    if len(lengths) == 1 and runs:
        periods = [abs(run.target_start - run.start) for run in runs]
        if all(not run.reverse and min(run.start, run.target_start) == 0 and
               run.length + period == lengths[0] and 0 < 2*period <= lengths[0]
               for run, period in zip(runs, periods)):
            return PeriodicGraph(lengths, gcd(*periods))
    try:
        return TiledGraph(lengths, runs, cut_limit)
    except TileLimit:
        return PackedGraph(lengths, runs)
