"""Exact enumeration for latent boundaries, conditional depths and Bayes risk."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def compositions(length, blocks):
    if blocks == 0:
        if length == 0:
            yield ()
        return
    for last in range(1, length + 1):
        for before in compositions(length - last, blocks - 1):
            yield (*before, last)


def direct_segmentation(columns, blocks, mask, duration):
    total = 0
    for lengths in compositions(len(columns), blocks):
        score = 1
        start = 0
        for length in lengths:
            current = columns[start:start + length]
            if len(set(current)) == 1:
                score *= duration(length) * mask[current[0]]
            else:
                score = 0
                break
            start += length
        total += score
    return total


def prefix_dp(columns, blocks, mask, duration):
    previous = [1] + [0] * len(columns)
    for _ in range(blocks):
        current = [0] * (len(columns) + 1)
        for j, code in enumerate(columns, 1):
            for start in range(j - 1, -1, -1):
                if columns[start] != code:
                    break
                current[j] += mask[code] * duration(j - start) * previous[start]
        previous = current
    return previous[-1]


def geometric_dp(columns, blocks, mask, stop):
    previous = [1] + [0] * len(columns)
    for _ in range(blocks):
        current = [0] * (len(columns) + 1)
        suffix = 0
        for j, code in enumerate(columns, 1):
            extend = j > 1 and code == columns[j - 2]
            suffix = stop * previous[j - 1] + ((1 - stop) * suffix if extend else 0)
            current[j] = mask[code] * suffix
        previous = current
    return previous[-1]


def check_segmentation():
    weights = (F(1, 2), F(1, 3), F(1, 6))
    trials = 0
    for size in range(6):
        for columns in product(range(3), repeat=size):
            for blocks in range(size + 2):
                for stop in (F(1, 3), F(3, 4)):
                    def duration(length):
                        return stop * (1 - stop) ** (length - 1)

                    expected = direct_segmentation(columns, blocks, weights, duration)
                    assert expected == prefix_dp(columns, blocks, weights, duration)
                    assert expected == geometric_dp(columns, blocks, weights, stop)
                    trials += 1
    return trials


def loss_masks(paths, lengths):
    laws = {}
    for bits in product((False, True), repeat=len(lengths)):
        mask = frozenset(i for i, path in enumerate(paths) if all(bits[e] for e in path))
        probability = prod(lengths[e] if present else 1 - lengths[e]
                           for e, present in enumerate(bits))
        laws[mask] = laws.get(mask, 0) + probability
    assert sum(laws.values()) == 1
    return laws


def check_root(paths, lengths):
    law = loss_masks(paths, lengths)
    visible = 1 - law[frozenset()]

    def observed(*leaves):
        return sum(value for mask, value in law.items() if mask.issuperset(leaves)) / visible

    singles = [observed(i) for i in range(len(paths))]
    log_score_exponentials = {
        (i, j): observed(i, j) / (singles[i] * singles[j])
        for i, j in combinations(range(len(paths)), 2)
    }
    assert min(log_score_exponentials.values()) == visible
    for i, path in enumerate(paths):
        assert singles[i] * visible == prod(lengths[e] for e in path)
    for (i, j), score in log_score_exponentials.items():
        shared = set(paths[i]) & set(paths[j])
        assert visible / score == prod(lengths[e] for e in shared)


def check_quartet_risk():
    paths_a = ((0, 2), (0, 3), (1, 4), (1, 5))
    paths_b = ((0, 2), (1, 3), (0, 4), (1, 5))
    a, b = [loss_masks(paths, (F(1, 2),) * 6) for paths in (paths_a, paths_b)]
    visible = 1 - a[frozenset()]
    assert visible == 1 - b[frozenset()] == F(39, 64)
    plus = frozenset((0, 1))
    minus = frozenset((0, 2))
    assert a[plus] == b[minus] == F(5, 64)
    assert b[plus] == a[minus] == F(1, 64)
    residue_odds = (1 + 3 * F(1, 4)) / (1 + 3 * F(1, 16))
    assert residue_odds == F(28, 19)
    odds = (a[plus] / b[plus])**2 * (a[minus] / b[minus]) / residue_odds
    assert odds == F(95, 28)
    assert 1 / residue_odds == F(19, 28)
    assert 1 / (5 * residue_odds) == F(19, 140)

    visible_masks = [mask for mask in a if mask]
    ratio = {mask: a[mask] / b[mask] for mask in visible_masks}
    true_risk, repeat_risk = F(0), F(0)
    excess_events = 0
    for data in product(visible_masks, repeat=3):
        pa = prod(a[mask] / visible for mask in data)
        pb = prod(b[mask] / visible for mask in data)
        for lengths in product((1, 3), repeat=3):
            fake_odds = prod(ratio[mask] ** size for mask, size in zip(data, lengths))
            exact_error = min(pa, pb) / 16
            if fake_odds == 1:
                fake_error = (pa + pb) / 32
            else:
                fake_error = (pb if fake_odds > 1 else pa) / 16
            true_risk += exact_error
            repeat_risk += fake_error
            excess_events += fake_error > exact_error
    assert true_risk == F(32575, 118638)
    assert repeat_risk == F(2515, 9126)
    assert repeat_risk - true_risk == F(20, 19773)
    return len(visible_masks)**3 * 8, excess_events


if __name__ == "__main__":
    count = check_segmentation()
    shapes = [
        ((0, 2), (0, 3), (1, 4), (1, 5)),
        ((0,), (1, 2), (1, 3, 4), (1, 3, 5)),
    ]
    for paths in shapes:
        for probabilities in ((F(2, 3),)*6, (F(2, 3), F(1, 2), F(3, 4))*2):
            check_root(paths, probabilities)
    cases, losses = check_quartet_risk()
    print(f"Checked {count} segmentation cases, four root recovery models, "
          f"and {cases} exact quartet outcomes with {losses} strict losses.")
