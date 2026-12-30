"""Check the QFM initialization event and every legal pass on its cuts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from verify import child_profile, cycle_support, eligible, initialize, quartet, rank, replay


def orientations(q):
    left, right = q
    for a, b in ((left, right), (right, left)):
        for x, y in product((a, a[::-1]), (b, b[::-1])):
            yield x + y


def legal_orders(taxa, profile, left, free):
    choices = eligible(taxa, left, free)
    if not choices:
        yield (), ()
        return
    ranks = {t: rank(profile, side) for t, side in choices.items()}
    best = max(ranks.values())
    for t, side in choices.items():
        if ranks[t] == best:
            for moves, scores in legal_orders(taxa, profile, side, free - {t}):
                yield (t, *moves), (best, *scores)


def check_node(taxa, profile, seeds, side, score):
    top = max(profile.values())
    tied = sum(f == top for f in profile.values())
    prefix = [quartet(q) for q in seeds]
    assert len(set(prefix)) == len(prefix)
    assert all(profile[q] == top for q in prefix)
    assert {x for q in seeds for x in q} == taxa
    for order in product(*(orientations(q) for q in prefix)):
        assert initialize(profile, order) in (side, taxa - side)
    cuts = (set(a) for k in range(2, len(taxa) - 1) for a in combinations(taxa, k))
    assert max(rank(profile, a)[0] for a in cuts) == score
    for left in (side, taxa - side):
        assert rank(profile, left)[0] == score
        for moves, scores in legal_orders(taxa, profile, left, taxa):
            assert replay(taxa, profile, left, moves, scores) == left
    probability = Fraction(1)
    for i in range(len(prefix)):
        probability /= tied - i
    return probability


def check_initialization():
    taxa = set(range(6))
    root = Counter(cycle_support(6))
    first = {0, 1, 2, 3}
    assert Counter(root.values()) == {1: 29}
    prob = check_node(taxa, root, [(2, 3, 4, 5), (0, 1, 4, 5)], first, 1)

    child = child_profile(root, first, 6)
    second = {0, 1, 6}
    assert Counter(child.values()) == {2: 8, 1: 2}
    prob *= check_node(first | {6}, child, [(2, 3, 0, 6), (2, 3, 1, 6)], second, 0)

    final = child_profile(child, second, 7)
    last = {0, 1}
    assert final == Counter({quartet((0, 1, 6, 7)): 4, quartet((0, 7, 1, 6)): 4})
    prob *= check_node(second | {7}, final, [(0, 1, 6, 7)], last, 0)
    assert [taxa - first, (first | {6}) - second, last] == [{4, 5}, {2, 3}, {0, 1}]
    assert prob == Fraction(1, 29 * 28 * 8 * 7 * 2)
    print(f"QFM initialization event has probability {prob} under uniform independent tie orders.")


if __name__ == "__main__":
    check_initialization()
