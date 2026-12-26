"""Exact rational block bounds for pair-projection and common-column COFFEE."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

ZERO = Fraction()
ONE = Fraction(1)


class PrefixMax:
    def __init__(self, size):
        self.data = [None] * (size + 1)

    def update(self, index, value):
        while index < len(self.data):
            old = self.data[index]
            self.data[index] = value if old is None else max(old, value)
            index += index & -index

    def query(self, index):
        result = None
        while index > 0:
            value = self.data[index]
            if value is not None:
                result = value if result is None else max(result, value)
            index -= index & -index
        return result


def pair_maximum(lengths, rewards, cutoff):
    """Maximum R - cutoff * projected_length over monotone pair paths."""
    a, b = lengths
    anchors = sorted((i, j, reward) for (i, j), reward in rewards.items() if reward)
    offsets = [i - j for i, j, _ in anchors]
    if all(i < k and j < l for (i, j, _), (k, l, _) in zip(anchors, anchors[1:])):
        ranks = {d: r for r, d in enumerate(sorted({0, a - b, *offsets}), 1)}
        size = len(ranks)
        lower, upper = PrefixMax(size), PrefixMax(size)

        def add(d, score):
            r = ranks[d]
            lower.update(r, score + cutoff * d)
            upper.update(size + 1 - r, score - cutoff * d)

        def best(d):
            r = ranks[d]
            left = lower.query(r)
            right = upper.query(size + 1 - r)
            candidates = [-cutoff * abs(d)]
            if left is not None:
                candidates.append(left - cutoff * d)
            if right is not None:
                candidates.append(right + cutoff * d)
            return max(candidates)

        add(0, ZERO)
        for (_, _, reward), d in zip(anchors, offsets):
            add(d, best(d) + 2 * reward)
        terminal = best(a - b)
    else:
        scores = []
        for k, (i, j, reward) in enumerate(anchors):
            d = offsets[k]
            best = -cutoff * abs(d)
            for r, (p, q, _) in enumerate(anchors[:k]):
                if p < i and q < j:
                    best = max(best, scores[r] - cutoff * abs(d - offsets[r]))
            scores.append(best + 2 * reward)
        terminal = max(
            [-cutoff * abs(a - b)]
            + [score - cutoff * abs(a - b - d) for score, d in zip(scores, offsets)]
        )
    return (terminal - cutoff * (a + b)) / 2


@dataclass(frozen=True)
class Totals:
    numerator: Fraction
    denominator: Fraction

    def __add__(self, other):
        return Totals(self.numerator + other.numerator, self.denominator + other.denominator)

    def __sub__(self, other):
        return Totals(self.numerator - other.numerator, self.denominator - other.denominator)

    @property
    def ratio(self):
        return self.numerator / self.denominator

    def residual(self, cutoff):
        return self.numerator - cutoff * self.denominator


@dataclass(frozen=True)
class Block:
    lengths: tuple
    weights: dict
    rewards: dict
    current: tuple

    def totals(self, columns, common=False):
        numerator = denominator = ZERO
        position = [0] * len(self.lengths)
        for column in columns:
            for row in column:
                position[row] += 1
            for (i, j), weight in self.weights.items():
                if common or i in column or j in column:
                    denominator += weight
                if i in column and j in column:
                    numerator += weight * self.rewards.get((i, j), {}).get(
                        (position[i], position[j]), 0
                    )
        if tuple(position) != self.lengths:
            raise ValueError("columns must use exactly the fixed row subsequences")
        return Totals(numerator, denominator)

    def min_denominator(self, common=False):
        if common:
            return sum(self.weights.values(), ZERO) * max(self.lengths, default=0)
        return sum(
            (weight * max(self.lengths[i], self.lengths[j])
             for (i, j), weight in self.weights.items()),
            ZERO,
        )

    def pair_bound(self, cutoff):
        return sum(
            (weight * pair_maximum(
                (self.lengths[i], self.lengths[j]), self.rewards.get((i, j), {}), cutoff
            ) for (i, j), weight in self.weights.items() if weight),
            ZERO,
        )

    def upper(self, cutoff, common=False):
        projected_bound = self.pair_bound(cutoff)
        if not common:
            return projected_bound
        length_bound = self.pair_bound(ZERO) - cutoff * self.min_denominator(common=True)
        return min(projected_bound, length_bound)

    def permanent(self, cutoff, common=False):
        before = self.totals(self.current, common)
        return all(self.upper(x, common) <= before.residual(x) for x in (cutoff, ONE))


def literal_paths(lengths):
    """Enumerate all column words for small independent checks."""
    if not any(lengths):
        yield ()
        return
    active = tuple(row for row, remaining in enumerate(lengths) if remaining)
    for size in range(1, len(active) + 1):
        for rows in combinations(active, size):
            column = frozenset(rows)
            rest = tuple(n - (i in column) for i, n in enumerate(lengths))
            for path in literal_paths(rest):
                yield (column,) + path


def refine_once(blocks, oracle, common=False, screened=True):
    """Select the best single replacement among disjoint proposed blocks.

    The caller supplies exact or exhaustive local candidate sets. This call
    returns a rational realized score, the selected replacement, and work counts.
    """
    original = [block.totals(block.current, common) for block in blocks]
    total = sum(original, Totals(ZERO, ZERO))
    baseline = total.ratio
    outside = [total - value for value in original]
    order = list(range(len(blocks)))
    if screened:
        def possible_gain(i):
            block = blocks[i]
            upper = outside[i].residual(baseline) + block.upper(baseline, common)
            denominator = outside[i].denominator + block.min_denominator(common)
            return max(ZERO, upper) / denominator

        order.sort(key=possible_gain, reverse=True)
    best, replacement = baseline, None
    called = visited = 0
    for i in order:
        block = blocks[i]
        if screened and outside[i].residual(best) + block.upper(best, common) <= 0:
            continue
        called += 1
        for path in oracle(i, block):
            visited += 1
            score = (outside[i] + block.totals(path, common)).ratio
            if score > best:
                best, replacement = score, (i, path)
    return best, replacement, called, visited
