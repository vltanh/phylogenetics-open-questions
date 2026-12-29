"""Matched constrained quartet searches under a symmetric binary substitution model."""

import json
from pathlib import Path
from random import Random
from itertools import product

PAIRS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


class Fitch:
    """Each bit of each mask allows that state as a local minimizer."""

    def __init__(self, width):
        self.mask = (1 << width) - 1
        self.calls = 0

    def tip(self, bits):
        return self.mask ^ bits, bits, 0

    def join(self, left, right):
        self.calls += 1
        a, b, score = left
        c, d, other = right
        both = self.mask ^ ((a & c) | (b & d))
        return ((a & c) | both, (b & d) | both, score + other + both.bit_count())

    def balanced(self, row):
        level = [self.tip(x) for x in row]
        while len(level) > 1:
            level = [self.join(a, b) for a, b in zip(level[::2], level[1::2], strict=True)]
        return level[0]

    def quartet(self, roots, order):
        a, b, c, d = (roots[i] for i in order)
        return self.join(self.join(a, b), self.join(c, d))[2]

    def scores(self, roots):
        return [self.quartet(roots, order) for order in PAIRS]


def search(rows, width):
    n = len(rows[0])
    assert len(rows) == 4 and n >= 2 and n.bit_count() == 1 and all(len(x) == n for x in rows)
    full = Fitch(width)
    scores = [full.quartet([full.balanced(row) for row in rows], order) for order in PAIRS]
    exact = Fitch(width)
    roots = [exact.balanced(row) for row in rows]
    assert exact.scores(roots) == scores
    single = Fitch(width)
    selected = []
    for row in rows:
        zero, one, cost = single.balanced(row)
        selected.append((zero, one & ~zero, cost))
    single_scores = single.scores(selected)

    # The shared reference leaf in each group is the first leaf.
    overlap = Fitch(width)
    references = [overlap.tip(row[0]) for row in rows]
    cache, bags = [], []
    for i, row in enumerate(rows):
        inside = overlap.balanced(row)
        cache.append(inside)
        group = references.copy()
        group[i] = inside
        bags.append(overlap.scores(group))

    winners = [[i for i, s in enumerate(v) if s == min(v)] for v in bags]
    resolved = all(w == winners[0] for w in winners) and len(winners[0]) == 1
    if resolved:
        merged = winners[0][0]
    else:
        refined = overlap.scores(cache)
        assert refined == scores
        merged = refined.index(min(refined))
    calls = [model.calls for model in (full, exact, single, overlap)]
    assert calls == [3*(4*n-1), 4*n+5, 4*n+5, 4*n+32+9*int(not resolved)]
    return scores, single_scores, bags, resolved, merged, calls


def verify_overlap():
    rows = [[r, x, x, x] for r, x in zip([2, 1, 2, 1], [0, 0, 3, 3], strict=True)]
    full, single, bags, resolved, merged, _ = search(rows, 2)
    assert full == single == [6, 8, 8]
    assert bags == [[4, 3, 4]]*4 and resolved and merged == 1


def simulate(size, width, exponent, seed, truth):
    rng = Random(seed)

    def transmit(bits, rate):
        mask = rng.getrandbits(width)
        for _ in range(rate-1):
            mask &= rng.getrandbits(width)
        return bits ^ mask

    left = rng.getrandbits(width)
    right = transmit(left, 4)
    rows = []
    for group in range(4):
        state = left if group in PAIRS[truth][:2] else right
        level = [transmit(state, 3)]
        while len(level) < size:
            level = [transmit(x, exponent) for x in level for _ in range(2)]
        rows.append(level)
    return rows


def benchmark(size, width, exponent, repeats, seed):
    keys = ('full', 'exact', 'single', 'overlap')
    hits = dict.fromkeys(keys, 0)
    costs = dict.fromkeys(keys, 0)
    loss = dict.fromkeys(keys, 0)
    suboptimal = dict.fromkeys(keys, 0)
    unique = resolved = 0
    for r in range(repeats):
        truth = r % 3
        rows = simulate(size, width, exponent, seed+r, truth)
        full, single, _, strict, merged, calls = search(rows, width)
        v = min(full)
        full_pick = full.index(v)
        unique += int(full.count(v) == 1)
        resolved += int(strict)
        picks = (full_pick, full_pick, single.index(min(single)), merged)
        for key, pick, updates in zip(keys, picks, calls, strict=True):
            hits[key] += int(pick == truth)
            costs[key] += updates
            loss[key] += full[pick] - v
            suboptimal[key] += int(full[pick] > v)
    return dict(tips_per_group=size, width=width, inner_denominator=2**exponent,
                trials=repeats, first_seed=seed, full_unique=unique,
                unrefined=resolved, true_quartet=hits, positive_regret=suboptimal,
                total_regret=loss, updates=costs)


def run():
    verify_overlap()
    return [benchmark(size, 256, exponent, 300, 20050900)
            for size, exponent in product((8, 64, 256), (3, 2))]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification.")
    results = run()
    assert json.loads(Path(__file__).with_name("results.json").read_text()) == results
    print(json.dumps(results, indent=2))
