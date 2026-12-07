"""Compressed support scoring, bundle alignment, and finite verification."""

import json
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from itertools import accumulate, combinations
from pathlib import Path
from random import Random


@dataclass(frozen=True)
class Diagonal:
    row_a: int
    start_a: int
    row_b: int
    start_b: int
    length: int

    def segment(self, row):
        if row == self.row_a:
            return self.start_a, self.row_b, self.start_b
        return self.start_b, self.row_a, self.start_a


@dataclass(frozen=True)
class Witness:
    row: int
    first: int
    last: int
    displacement: int
    reward: int

    def pairs(self):
        return [(t, t + self.displacement) for t in range(self.first, self.last + 1)]


@dataclass(frozen=True)
class Block:
    first: int
    last: int
    displacement: int
    reward: int

    def contains(self, witness):
        return (self.displacement == witness.displacement
                and self.first <= witness.first <= witness.last <= self.last)


def clipped_overlap(anchor, diagonal, diagonal_weight):
    shared = {anchor.row_a, anchor.row_b} & {diagonal.row_a, diagonal.row_b}
    if len(shared) != 1:
        return None
    shared_row = next(iter(shared))
    origin, anchor_other, anchor_begin = anchor.segment(shared_row)
    start, third_row, third_begin = diagonal.segment(shared_row)
    first = max(origin, start) - origin
    last = min(origin + anchor.length, start + diagonal.length) - origin - 1
    if first > last:
        return None
    displacement = origin - start + third_begin
    induced = Diagonal(anchor_other, anchor_begin + first, third_row,
                       displacement + first, last - first + 1)
    return Witness(third_row, first, last, displacement, diagonal_weight(induced))


def candidate_blocks(witnesses):
    by_displacement = defaultdict(list)
    for witness in witnesses:
        by_displacement[witness.displacement].append(witness)
    blocks = []
    for displacement, group in by_displacement.items():
        at_end = defaultdict(list)
        for witness in group:
            at_end[witness.last].append(witness)
        ends = sorted(at_end)
        for first in sorted({witness.first for witness in group}):
            running = 0
            for last in ends:
                running += sum(witness.reward for witness in at_end[last] if witness.first >= first)
                if first <= last and running:
                    blocks.append(Block(first, last, displacement, running))
    return blocks


class PrefixMaxima:
    """Fenwick tree carrying both a score and the block attaining it."""

    def __init__(self, size):
        self.values = [(0, -1)] * (size + 1)

    def update(self, index, value):
        while index < len(self.values):
            self.values[index] = max(self.values[index], value)
            index += index & -index

    def query(self, index):
        best = (0, -1)
        while index > 0:
            best = max(best, self.values[index])
            index -= index & -index
        return best


def optimum_row(witnesses):
    blocks = candidate_blocks(witnesses)
    if not blocks:
        return 0, []
    ends = sorted({b.last + b.displacement for b in blocks})
    index = PrefixMaxima(len(ends))
    events = sorted((coordinate, event, i)
                    for i, b in enumerate(blocks)
                    for coordinate, event in ((b.first, 0), (b.last, 1)))
    scores = [0] * len(blocks)
    predecessor = [-1] * len(blocks)
    for _, event, i in events:
        b = blocks[i]
        if event == 0:
            previous, predecessor[i] = index.query(bisect_left(ends, b.first + b.displacement))
            scores[i] = b.reward + previous
        else:
            index.update(bisect_left(ends, b.last + b.displacement) + 1, (scores[i], i))
    best, i = max((score, i) for i, score in enumerate(scores))
    selected = []
    while i != -1:
        selected.extend(w for w in witnesses if blocks[i].contains(w))
        i = predecessor[i]
    return best, selected


def optimum_overlaps(witnesses):
    groups = defaultdict(list)
    for witness in witnesses:
        groups[witness.row].append(witness)
    score = 0
    selected = []
    for group in groups.values():
        bonus, chosen = optimum_row(group)
        score += bonus
        selected.extend(chosen)
    return score, selected


def matches(anchor, witnesses):
    added = [anchor]
    for w in witnesses:
        added.append(Diagonal(anchor.row_a, anchor.start_a + w.first, w.row,
                              w.first + w.displacement, w.last - w.first + 1))
    return added


def alignment_columns(lengths, diagonals):
    """Return columns as (row, position) lists, or None for a cyclic quotient."""
    offsets = list(accumulate(lengths, initial=0))
    parents = list(range(offsets[-1]))

    def representative(i):
        while parents[i] != i:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    for fragment in diagonals:
        i = offsets[fragment.row_a] + fragment.start_a
        j = offsets[fragment.row_b] + fragment.start_b
        for d in range(fragment.length):
            parents[representative(i + d)] = representative(j + d)

    by_class = defaultdict(list)
    children = defaultdict(set)
    for row, length in enumerate(lengths):
        previous = None
        for position in range(length):
            root = representative(offsets[row] + position)
            by_class[root].append((row, position))
            if previous is not None:
                children[previous].add(root)
            previous = root
    indegree = dict.fromkeys(by_class, 0)
    for next_classes in children.values():
        for target in next_classes:
            indegree[target] += 1
    ready = [root for root in indegree if indegree[root] == 0]
    columns = []
    for root in ready:
        columns.append(by_class[root])
        for target in sorted(children[root]):
            indegree[target] -= 1
            if indegree[target] == 0:
                ready.append(target)
    return columns if len(columns) == len(by_class) else None


def greedy_bundles(lengths, library, diagonal_weight):
    items = []
    for focal in library:
        witnesses = [w for other in library if (w := clipped_overlap(focal, other, diagonal_weight))]
        bonus, chosen = optimum_overlaps(witnesses)
        items.append((diagonal_weight(focal) + bonus, matches(focal, chosen)))
    accepted = []
    for _, bundle in sorted(items, key=lambda item: -item[0]):
        candidate = accepted + bundle
        if alignment_columns(lengths, candidate) is not None:
            accepted = candidate
    return alignment_columns(lengths, accepted), accepted


def point_consistent(witnesses):
    by_row = defaultdict(set)
    for witness in witnesses:
        by_row[witness.row].update(witness.pairs())
    for row in by_row.values():
        ordered = sorted(row)
        if any(t >= u or a >= b for (t, a), (u, b) in zip(ordered, ordered[1:])):
            return False
    return True


def exhaustive(witnesses):
    for size in range(len(witnesses) + 1):
        yield from combinations(witnesses, size)


def check_columns(lengths, columns, fragments):
    coords = {pos: i for i, column in enumerate(columns) for pos in column}
    for row, length in enumerate(lengths):
        row_positions = [coords[row, i] for i in range(length)]
        assert all(i < j for i, j in zip(row_positions, row_positions[1:]))
    for f in fragments:
        for j in range(f.length):
            assert coords[f.row_a, f.start_a + j] == coords[f.row_b, f.start_b + j]


def run():
    rng = Random(12102)
    lengths = (8, 8, 8, 8)
    anchor = Diagonal(0, 0, 1, 0, 6)
    optimum_comparisons = global_comparisons = 0
    for _ in range(384):
        witnesses = []
        for _ in range(rng.randrange(9)):
            length = rng.randrange(1, 5)
            first = rng.randrange(7 - length)
            start = rng.randrange(9 - length)
            witnesses.append(Witness(rng.randrange(2, 4), first, first + length - 1,
                                     start - first, rng.randrange(10)))
        exact = 0
        for candidate in exhaustive(witnesses):
            feasible = point_consistent(candidate)
            columns = alignment_columns(lengths, matches(anchor, candidate))
            assert feasible == (columns is not None)
            if feasible:
                exact = max(exact, sum(w.reward for w in candidate))
            global_comparisons += 1
        score, chosen = optimum_overlaps(witnesses)
        assert score == exact == sum(w.reward for w in chosen)
        assert point_consistent(chosen)
        check_columns(lengths, alignment_columns(lengths, matches(anchor, chosen)), matches(anchor, chosen))
        optimum_comparisons += 1
    witness_set = [Witness(2, 0, 1, 1, 7), Witness(2, 1, 2, -1, 6), Witness(3, 0, 2, 0, 5)]
    bonus, chosen = optimum_overlaps(witness_set)
    assert bonus == 12 and sum(w.reward for w in witness_set) == 18
    assert set(chosen) == {witness_set[0], witness_set[2]}
    assert optimum_overlaps([Witness(2, 0, 0, 0, 1), Witness(2, 0, 0, 1, 1)])[0] == 1
    signed = [Witness(2, -5, -3, 2, 5), Witness(2, -2, 0, 2, 7),
              Witness(2, -2, 1, -3, 11), Witness(3, -5, 1, 0, 4)]
    expected = max(sum(w.reward for w in subset) for subset in exhaustive(signed)
                   if point_consistent(subset))
    signed_score, signed_witnesses = optimum_overlaps(signed)
    assert signed_score == expected == 16
    assert point_consistent(signed_witnesses)
    long_witnesses = [Witness(2, 0, 10 ** 12, 0, 7), Witness(2, 1, 10 ** 12 + 1, 0, 8),
                      Witness(2, 1, 10 ** 12 + 1, 1, 6)]
    assert optimum_overlaps(long_witnesses)[0] == 15
    focal = Diagonal(0, 3, 1, 2, 4)
    library = [focal, Diagonal(1, 0, 2, 4, 6), Diagonal(0, 4, 2, 1, 4), Diagonal(1, 2, 3, 0, 3)]
    clipping = clipped_overlap(focal, library[1], lambda induced: induced.length)
    assert clipping == Witness(2, 0, 3, 6, 4)
    reversed_fragment = Diagonal(2, 4, 1, 0, 6)
    assert clipping == clipped_overlap(focal, reversed_fragment, lambda induced: induced.length)
    lengths = (8, 8, 10, 8)
    columns, used = greedy_bundles(lengths, library, lambda induced: induced.length)
    check_columns(lengths, columns, used)
    assert used and len(columns) < sum(lengths)
    return {'subset_feasibility_checks': global_comparisons, 'library_optimum_checks': optimum_comparisons,
            'example_raw_overlap': 18, 'example_realizable_overlap': bonus,
            'long_witness_maximum': 15, 'short_example_alignment_columns': len(columns)}


if __name__ == '__main__':
    output = json.dumps(run(), indent=2, sort_keys=True) + '\n'
    target = Path(__file__).with_name('results.json')
    if target.exists():
        assert target.read_text() == output
    print(output, end='')
