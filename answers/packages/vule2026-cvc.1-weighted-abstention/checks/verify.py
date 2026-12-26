"""Exact checks for ternary vote weights and the held-out edge mask."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log


def cvc_keep(votes, threshold, constrained):
    eligible = sum(v != 0 for v in votes) if constrained else len(votes)
    support = sum(v == 1 for v in votes)
    return bool(support and Q(support, eligible) >= threshold)


def vote_law(votes, truth, coverage, accuracy):
    mass = Q(1)
    for vote, cover, correct in zip(votes, coverage, accuracy):
        mass *= (1 - cover if vote == 0 else cover *
                 (correct if vote == truth else 1 - correct))
    return mass


def check_pair_calibration():
    coverage = (Q(2, 3), Q(4, 5))
    patterns = list(product((-1, 0, 1), repeat=2))

    def law(prior, acc):
        return {v: prior * vote_law(v, 1, coverage, acc)
                + (1 - prior) * vote_law(v, -1, coverage, acc)
                for v in patterns}

    assert law(Q(1, 2), (Q(9, 10), Q(3, 5))) == law(Q(1, 2), (Q(7, 10), Q(7, 10)))
    for prior, second in product((Q(2, 7), Q(5, 6)), (Q(1, 5), Q(4, 5))):
        acc = (Q(3, 4), second)
        masses = law(prior, acc)
        means = [sum(v[i] * p for v, p in masses.items()) for i in range(2)]
        cross = sum(v[0] * v[1] * p for v, p in masses.items())
        anchor = coverage[0] * (2 * acc[0] - 1)
        assert cross * means[0] / means[1] == anchor**2
        assert means[0] / anchor == 2 * prior - 1
        assert cross / anchor == coverage[1] * (2 * second - 1)


def verify_votes():
    check_pair_calibration()
    checked = 0
    for prior in (Q(1, 7), Q(1, 2), Q(3, 4)):
        cover = [Q(1, 5), Q(4, 5), Q(9, 10), Q(2, 3)]
        accuracy = [Q(9, 10), Q(3, 5), Q(4, 5), Q(1, 5)]
        means = [Q(0)] * len(cover)
        active = [Q(0)] * len(cover)
        pairs = {edge: Q(0) for edge in combinations(range(len(cover)), 2)}
        for votes in product((-1, 0, 1), repeat=len(cover)):
            same = prior * vote_law(votes, 1, cover, accuracy)
            different = (1 - prior) * vote_law(votes, -1, cover, accuracy)
            odds = prior / (1 - prior)
            for vote, acc in zip(votes, accuracy):
                odds *= (acc / (1 - acc)) ** vote
            assert same / different == odds
            total = same + different
            for j, vote in enumerate(votes):
                means[j] += vote * total
                active[j] += abs(vote) * total
            for i, j in pairs:
                pairs[i, j] += votes[i] * votes[j] * total
            checked += 1
        t = cover[0] * (2 * accuracy[0] - 1)
        assert pairs[0, 1] * pairs[0, 2] / pairs[1, 2] == t * t
        assert active == cover
        assert [(1 + value / t / cover[j]) / 2 for (i, j), value in pairs.items()
                if i == 0] == accuracy[1:]
        assert (1 + means[0] / t) / 2 == prior
    for pattern in product((-1, 0, 1), repeat=2):
        assert cvc_keep(pattern, Q(1, 2), False) == (1 in pattern)
        assert cvc_keep(pattern, Q(1, 2), True) == (1 in pattern)
    return checked


def verify_masks():
    checks = 0
    for fragments in product(range(2, 5), repeat=3):
        for abstainers in range(1, 5):
            group = [None] * abstainers
            group.extend(i for i, size in enumerate(fragments) for _ in range(size))
            n = len(group)
            def vote_to_keep(u, v):
                return cvc_keep((1, 0 if u is None or v is None else (1 if u == v else -1)),
                                Q(1), True)

            permitted = {(i, j): vote_to_keep(i, j) for i in set(group) for j in set(group)}
            for index, fragment in enumerate(group):
                observed = sum(permitted[fragment, other] for j, other in enumerate(group) if index != j)
                required = n - 1 if fragment is None else abstainers + fragments[fragment] - 1
                assert observed == required
            assert sum(vote_to_keep(i, j + len(fragments) if j is not None else None)
                       for i in group for j in group) == n**2 - (n - abstainers)**2
            for k in range(1, n // 2 + 1):
                sides = combinations(range(n), k)
                for side in sides:
                    chosen = set(side)
                    observed = sum(permitted[group[i], group[j]] for i in side
                                   for j in range(n) if j not in chosen)
                    inside_abstaining = sum(group[i] is None for i in side)
                    abstaining_lower = inside_abstaining * (n - k) + (
                        k - inside_abstaining) * (abstainers - inside_abstaining)
                    assert observed >= abstaining_lower
                    checks += 1
    c = 1 / log(10)
    assert 0.7 * (2 * 0.3 - 0.3**2) < c < 0.7
    x = 6 * (0.3 + (1 - 0.3) / 2)
    assert x - c + c * log(c / x) > 1
    return checks


if __name__ == '__main__':
    print(f'Checked {verify_votes()} posterior vote weights and {verify_masks()} masked cuts.')
