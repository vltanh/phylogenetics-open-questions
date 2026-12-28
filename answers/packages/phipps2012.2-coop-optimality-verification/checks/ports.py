"""Represent placements by aligned segments of the matching of split endpoints."""

from bisect import bisect_right
from collections import defaultdict
from functools import cache
from itertools import combinations

EMPTY = frozenset({()})


def flip_count(events):
    return sum(e.bit_count() for e in events)


@cache
def advance(profile, mask):
    return profile | frozenset(
        old + (e,) for old in profile for e in (1, 2, 3)
        if e & mask == e and flip_count(old) + e.bit_count() <= 2
    )


def profile_word(word):
    result = EMPTY
    for bit in word:
        result = advance(result, bit)
    return result


def segments(word, parts):
    """One realization per sequence of profiles and separating masks."""
    if parts == 1:
        yield (len(word) + 1,)
        return
    states = {((EMPTY,), ()): (1,)}
    for i, mask in enumerate(word):
        nxt = {}
        for (profiles, seams), lengths in states.items():
            if len(profiles) + len(word) - i > parts:
                keep = profiles[:-1] + (advance(profiles[-1], mask),)
                nxt.setdefault((keep, seams), lengths[:-1] + (lengths[-1] + 1,))
            if len(profiles) < parts:
                split = (profiles + (EMPTY,), seams + (mask,))
                nxt.setdefault(split, lengths + (1,))
        states = nxt
    yield from states.values()


class Ports:
    def __init__(self, n, support):
        self.n = n
        self.support = tuple(sorted(support))
        ends = [(i, j) for a, b in support for i, j in ((a, b), (b, a))]
        ends.sort(key=lambda ab: (ab[0], (ab[1] - ab[0]) % n))
        self.gaps = tuple(a for a, _ in ends)
        if set(self.gaps) != set(range(n)):
            raise ValueError("Every gap must have a positive split endpoint")
        index = {pair: i for i, pair in enumerate(ends)}
        if len(index) != len(ends):
            raise ValueError("Aggregate each split before building its ports")
        mate = tuple(index[b, a] for a, b in ends)
        size = len(mate)
        lift = [m if i < m else m + size for i, m in enumerate(mate)]
        self.faults = sum(lift[i] >= lift[i + 1] for i in range(size - 1))
        self.faults += lift[-1] >= lift[0] + size
        runs = [0]
        for i in range(1, size):
            runs.append(runs[-1] + (lift[i - 1] >= lift[i]))
        lanes = defaultdict(list)
        for i, m in enumerate(mate):
            if i < m:
                lanes[runs[i], runs[m]].append((i, m))
        self.lanes = []
        for pairs in lanes.values():
            i, j = pairs[0]
            if any((x, y) != (i + k, j + k) for k, (x, y) in enumerate(pairs)):
                raise ValueError("Partner blocks are not aligned")
            masks = tuple((self.gaps[x] != self.gaps[x + 1]) +
                          2 * (self.gaps[y] != self.gaps[y + 1])
                          for x, y in pairs[:-1])
            self.lanes.append((i, j, masks))

    def partitions(self, budget):
        """A cut within a ladder must change at least one of the roles."""
        fixed, variable = [], []
        for x, y, masks in self.lanes:
            if not masks:
                fixed.append((x, y, 1))
            else:
                variable.append((x, y, masks))
        # Subdivide only ladders containing a role boundary.
        for k in range(min(len(variable), budget) + 1):
            for split in combinations(range(len(variable)), k):
                common = tuple(fixed) + tuple((x, y, len(m) + 1)
                    for i, (x, y, m) in enumerate(variable) if i not in split)

                def visit(pos, left, cells, paired):
                    if pos == k:
                        yield cells, paired
                        return
                    x, y, masks = variable[split[pos]]
                    for cuts in range(1, min(len(masks), left - (k - pos - 1)) + 1):
                        for sizes in segments(masks, cuts + 1):
                            i, j = x, y
                            added = []
                            for size in sizes:
                                added.append((i, j, size))
                                i, j = i + size, j + size
                            seams = tuple((i, j) for i, j, _ in added[1:])
                            yield from visit(pos + 1, left - cuts,
                                             cells + tuple(added), paired + seams)

                yield from visit(0, budget, common, ())

    def placements(self, flags):
        """Return gap partitions realizing all profiles for the ordered roles."""
        r = len(flags)
        if (r > self.n or self.faults > r or
                (all(flags) and r != self.n)):
            return
        yielded = set()
        for cells, paired in self.partitions(r - 1):
            cuts = sorted(a for i, j, _ in cells for a in (i, j)
                          if a and self.gaps[a] != self.gaps[a - 1])
            for choice in combinations(cuts, r - 1):
                if any(i not in choice and j not in choice for i, j in paired):
                    continue
                starts = (0,) + tuple(self.gaps[i] for i in choice) + (self.n,)
                if any(flag and starts[i + 1] != starts[i] + 1
                       for i, flag in enumerate(flags)):
                    continue
                if starts not in yielded:
                    yielded.add(starts)
                    yield starts


def partitions_direct(n, flags):
    """Small-instance control using every ordered positive composition."""
    for cuts in combinations(range(1, n), len(flags) - 1):
        starts = (0,) + cuts + (n,)
        if all(not flag or starts[i + 1] == starts[i] + 1
               for i, flag in enumerate(flags)):
            yield starts


def assign(starts, roles):
    return tuple(roles[bisect_right(starts, i) - 1][0] for i in range(starts[-1]))


def shifts(n, support):
    seen = set()
    for k in range(n):
        moved = tuple(sorted(tuple(sorted(((a + k) % n, (b + k) % n)))
                             for a, b in support))
        if moved not in seen:
            seen.add(moved)
            yield Ports(n, moved)

def representatives(pairs):
    """Select the end columns and a free interior column, or trim constant sides."""
    if len(pairs) <= 3:
        return pairs
    (a, b), (c, d) = pairs[0], pairs[-1]
    for u, v in pairs[1:-1]:
        if a < u < c and b < v < d:
            return pairs[0], (u, v), pairs[-1]

    def fan(group):
        if len(group) <= 3:
            return group
        return group[0], group[1], group[-1]

    pivot = next((i for i, (u, v) in enumerate(pairs)
                  if u > a and v > b), len(pairs))
    return fan(pairs[:pivot]) + fan(pairs[pivot:])


def shrink(ports):
    """Return a unit-support instance after removing redundant columns and empty gaps."""
    selected = []
    for i, j, masks in ports.lanes:
        pairs = tuple((ports.gaps[i + k], ports.gaps[j + k])
                      for k in range(1 + len(masks)))
        selected.extend(representatives(pairs))
    positions = sorted({x for pair in selected for x in pair})
    pos = {x: i for i, x in enumerate(positions)}
    return len(positions), tuple(sorted((pos[x], pos[y]) for x, y in selected))
