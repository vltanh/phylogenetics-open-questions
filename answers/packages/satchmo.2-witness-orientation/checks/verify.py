"""Verify the closed interval of loss differences and its anchor updates."""

from bisect import bisect_left, bisect_right
from itertools import combinations, product
from random import Random


def exclusive_pairs(first, second):
    """Split the exclusive pairs of two lists ordered by column."""
    p, q = [], []
    i = j = 0
    while i < len(first) and j < len(second):
        if first[i] < second[j]:
            p.append(first[i])
            i += 1
        elif second[j] < first[i]:
            q.append(second[j])
            j += 1
        else:
            i += 1
            j += 1
    p.extend(first[i:])
    q.extend(second[j:])
    return p, q

class RangeSum:
    """Point access and range clearing on nonnegative weights."""

    def __init__(self, values):
        self.size = 1 << (max(1, len(values)) - 1).bit_length()
        self.tree = [0] * (2 * self.size)
        self.tree[self.size:self.size + len(values)] = values
        for index in range(self.size - 1, 0, -1):
            self.tree[index] = self.tree[2 * index] + self.tree[2 * index + 1]

    @property
    def total(self):
        return self.tree[1]

    def at(self, element):
        node = self.size + element
        value = self.tree[node]
        while node > 1:
            node //= 2
            if self.tree[node] == 0:
                return 0
        return value

    def clear(self, first, last):
        def visit(node, lo, hi):
            if not self.tree[node] or hi <= first or last <= lo:
                return
            if first <= lo and hi <= last:
                self.tree[node] = 0
                return
            middle = (lo + hi) // 2
            visit(2 * node, lo, middle)
            visit(2 * node + 1, middle, hi)
            self.tree[node] = self.tree[2 * node] + self.tree[2 * node + 1]

        if first < last:
            visit(1, 0, self.size)


class ExclusivePairs:
    def __init__(self, ordered, witnesses, excluded, weight):
        self.points = ordered
        self.x = [x for x, _ in ordered]
        self.y = [y for _, y in ordered]
        self.full_mass = sum(weight(pair) for pair in ordered)
        self.forced_mass = 0
        optional = []
        witness_index = 0
        for pair in ordered:
            while (witness_index < len(witnesses)
                   and witnesses[witness_index][0] < pair[0]):
                witness_index += 1
            if witness_index < len(witnesses) and witnesses[witness_index] == pair:
                self.forced_mass += weight(pair)
                optional.append(0)
                continue
            previous = witnesses[witness_index - 1] if witness_index else None
            following = witnesses[witness_index] if witness_index < len(witnesses) else None
            can_add = (
                pair not in excluded
                and (previous is None or previous[1] < pair[1])
                and (following is None
                     or (pair[0] < following[0] and pair[1] < following[1]))
            )
            optional.append(weight(pair) if can_add else 0)
        self.remaining = RangeSum(optional)

    def add_anchor(self, anchor):
        """Assume the new anchor is valid, allowed, and compatible with earlier anchors."""
        ax, ay = anchor
        first = min(bisect_left(self.x, ax), bisect_left(self.y, ay))
        last = max(bisect_right(self.x, ax), bisect_right(self.y, ay))
        index = bisect_left(self.points, anchor)
        if index < len(self.points) and self.points[index] == anchor:
            self.forced_mass += self.remaining.at(index)
        self.remaining.clear(first, last)


class OrientationScore:
    def __init__(self, first, second, witnesses, excluded, weight, false_cost, missed_cost):
        p, q = exclusive_pairs(first, second)
        self.p = ExclusivePairs(p, witnesses, excluded, weight)
        self.q = ExclusivePairs(q, witnesses, excluded, weight)
        self.base = false_cost * (self.p.full_mass - self.q.full_mass)
        self.multiplier = false_cost + missed_cost

    def add_anchor(self, witness):
        self.p.add_anchor(witness)
        self.q.add_anchor(witness)

    def loss_interval(self):
        center = self.base - self.multiplier * (self.p.forced_mass - self.q.forced_mass)
        return (center - self.multiplier * self.p.remaining.total,
                center + self.multiplier * self.q.remaining.total)

    def regrets(self):
        lower, upper = self.loss_interval()
        return max(0, upper), max(0, -lower)


def all_matchings(m, n):
    for size in range(min(m, n) + 1):
        for a in combinations(range(m), size):
            for b in combinations(range(n), size):
                yield tuple(zip(a, b))


def brute_interval(first, second, candidates, required, excluded, weight, a, b):
    def loss(prediction, truth):
        return (a * sum(weight(e) for e in prediction - truth)
                + b * sum(weight(e) for e in truth - prediction))

    first, second = set(first), set(second)
    differences = [loss(first, truth) - loss(second, truth)
                   for truth in candidates if required <= truth and not (excluded & truth)]
    assert differences
    return min(differences), max(differences)


def main():
    static_cases = incremental_states = 0
    rng = Random(20261202)
    for m, n in product(range(1, 4), repeat=2):
        points = tuple(product(range(m), range(n)))
        matchings = list(all_matchings(m, n))
        truths = [set(truth) for truth in matchings]
        for first, second, anchors in product(matchings, repeat=3):
            required = set(anchors)
            excluded = {e for e in points if e not in required and rng.random() < 0.2}
            weights = {e: rng.randrange(5) for e in points}
            a, b = rng.randrange(4), rng.randrange(4)
            weight = weights.__getitem__
            expected = brute_interval(first, second, truths, required, excluded, weight, a, b)
            result = OrientationScore(first, second, anchors, excluded, weight, a, b)
            assert result.loss_interval() == expected
            assert result.regrets() == (max(0, expected[1]), max(0, -expected[0]))
            first_set, second_set = set(first), set(second)
            if (required <= first_set and required <= second_set
                    and not excluded & (first_set | second_set)):
                p_mass = sum(weight(e) for e in first_set - second_set)
                q_mass = sum(weight(e) for e in second_set - first_set)
                assert expected == (-a * q_mass - b * p_mass, a * p_mass + b * q_mass)
            static_cases += 1

            incremental = OrientationScore(first, second, (), excluded, weight, a, b)
            inserted = set()
            shuffled = list(anchors)
            rng.shuffle(shuffled)
            for anchor in shuffled:
                incremental.add_anchor(anchor)
                inserted.add(anchor)
                expected_update = brute_interval(
                    first, second, truths, inserted, excluded, weight, a, b)
                assert incremental.loss_interval() == expected_update
                incremental_states += 1
    # One witness certifies the preferred orientation among incompatible pairs.
    prefer = OrientationScore(((0, 1),), ((0, 0),), ((0, 0),), set(), lambda _: 1, 1, 1)
    assert prefer.regrets() == (2, 0)
    print(f"Checked {static_cases:,} weighted instances and {incremental_states:,} anchor updates")


if __name__ == "__main__":
    main()
