"""Exact conditional path prediction in a finite emitting pair HMM.

Each arc is (origin, destination, left_output, right_output). An output
is one letter or the empty string. Number duplicate arcs separately.
Supply a single start state and the states with a termination transition.
Weights may be unknown. Every path in a labeled-count class has equal weight.
"""

from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations


class ConfidenceSet:
    def __init__(self, left, right, arcs, start, ends, center, coverage=Fraction(19, 20)):
        """center is a compatible sequence of lattice steps like [(1, 0), (1, 1)]."""
        coverage = Fraction(coverage)
        if not 0 < coverage <= 1:
            raise ValueError("coverage must be in (0,1]")
        self.arcs = tuple(arcs)
        self.start = start
        self.ends = frozenset(ends)
        self.m, self.n = len(left), len(right)
        by_origin = defaultdict(list)
        for i, (origin, dest, a, b) in enumerate(self.arcs):
            if (not a and not b) or len(a) > 1 or len(b) > 1:
                raise ValueError("each emitting arc must advance one or both tapes")
            by_origin[origin].append((i, dest, a, b))

        center_edges = set()
        i = j = 0
        for di, dj in center:
            if (di, dj) not in ((1, 0), (0, 1), (1, 1)):
                raise ValueError("invalid center step")
            center_edges.add((i, j, di, dj))
            i, j = i + di, j + dj
        if (i, j) != (self.m, self.n):
            raise ValueError("center must reach the end of both strings")
        self.center_length = len(center_edges)

        @cache
        def successors(i, j, state):
            rows = []
            for label, dest, a, b in by_origin[state]:
                if left.startswith(a, i) and right.startswith(b, j):
                    di, dj = len(a), len(b)
                    change = -1 if (i, j, di, dj) in center_edges else 1
                    rows.append((label, (i + di, j + dj, dest), change))
            return rows

        self.successors = successors
        zero = (0,) * len(self.arcs)
        layers = defaultdict(lambda: defaultdict(Counter))
        layers[0, 0][start][zero, self.center_length] = 1
        histograms = defaultdict(Counter)
        for i in range(self.m + 1):
            for j in range(self.n + 1):
                for state, histogram in layers.pop((i, j), {}).items():
                    if (i, j) == (self.m, self.n) and state in self.ends:
                        for (counts, distance), count in histogram.items():
                            histograms[state, counts][distance] += count
                    for label, (ni, nj, dest), change in successors(i, j, state):
                        dest_hist = layers[ni, nj][dest]
                        for (counts, distance), count in histogram.items():
                            new_counts = list(counts)
                            new_counts[label] += 1
                            dest_hist[tuple(new_counts), distance + change] += count
        self.boundaries = {}
        for group, hist in histograms.items():
            size = sum(hist.values())
            quota = -(-size * coverage.numerator // coverage.denominator)
            for distance, count in sorted(hist.items()):
                if count >= quota:
                    self.boundaries[group] = (distance, quota)
                    break
                quota -= count

    def accepts(self, path):
        """Test one complete HMM path represented by a sequence of arc indices."""
        labels = tuple(path)
        position = (0, 0, self.start)
        counts = [0] * len(self.arcs)
        distance = self.center_length
        for index in labels:
            for label, dest, change in self.successors(*position):
                if index == label:
                    position = dest
                    distance += change
                    counts[label] += 1
                    break
            else:
                return False
        if position[:2] != (self.m, self.n) or position[2] not in self.ends:
            return False
        end_state = position[2]
        cutoff, quota = self.boundaries[end_state, tuple(counts)]
        if distance != cutoff:
            return distance < cutoff

        memo = {}

        def completions(position, remaining, score):
            key = (position, remaining, score)
            stack = [key]
            while stack:
                item = stack[-1]
                pos, rem, value = item
                if item in memo:
                    stack.pop()
                elif not any(rem):
                    memo[item] = int(pos == (self.m, self.n, end_state) and value == cutoff)
                else:
                    children = [(dest, remove(rem, label), value + change)
                                for label, dest, change in self.successors(*pos) if rem[label]]
                    missing = next((child for child in children if child not in memo), None)
                    if missing is None:
                        memo[item] = sum(memo[child] for child in children)
                    else:
                        stack.append(missing)
            return memo[key]

        def remove(remaining, label):
            return remaining[:label] + (remaining[label] - 1,) + remaining[label + 1:]

        position = (0, 0, self.start)
        remaining = tuple(counts)
        score = self.center_length
        rank = 1
        for index in labels:
            for label, dest, change in self.successors(*position):
                if not remaining[label]:
                    continue
                if label == index:
                    position, remaining, score = dest, remove(remaining, label), score + change
                    break
                rank += completions(dest, remove(remaining, label), score + change)
                if rank > quota:
                    return False
        return True


def check():
    from math import comb

    arcs = [(0, 0, 'A', ''), (0, 0, '', 'A')]
    for n in range(6):
        region = ConfidenceSet('A' * n, 'A' * n, arcs, 0, {0}, [(1, 0)] * n + [(0, 1)] * n)
        paths = []
        for left in combinations(range(2 * n), n):
            paths.append(tuple(0 if i in left else 1 for i in range(2 * n)))
        assert sum(region.accepts(path) for path in paths) == -(-19 * comb(2 * n, n) // 20)
    # TKF91 match/insert sector, beginning and ending with a match.
    arcs = [('S', 'M', 'A', 'A'), ('M', 'M', 'A', 'A'),
            ('M', 'I', '', 'A'), ('I', 'M', 'A', 'A')]
    region = ConfidenceSet('A' * 7, 'A' * 10, arcs, 'S', {'M'}, [(1, 1)] * 7 + [(0, 1)] * 3)
    paths = [[0] + [arc for j in range(6) for arc in ((2, 3) if j in starts else (1,))]
             for starts in combinations(range(6), 3)]
    assert len(paths) == 20 and sum(region.accepts(path) for path in paths) == 19
    print('Exact 95% quotas passed for n = 0 through 5, including 19 of 20 at n = 3.')


if __name__ == '__main__':
    check()
