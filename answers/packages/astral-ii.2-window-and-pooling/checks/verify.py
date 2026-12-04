"""Exact finite checks for the two-segment hard-vote model."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

EMISSION = (93, 17, 9, 9)
OTHER_EMISSION = (93, 9, 17, 9)


def cfn_probability(pattern, pendant, internal):
    result = F(1)
    for i, j in combinations(range(4), 2):
        result += pendant ** 2 * (1 if i // 2 == j // 2 else internal) * pattern[i] * pattern[j]
    result += pendant ** 4 * pattern[0] * pattern[1] * pattern[2] * pattern[3]
    return result / 16


def site_pattern_check():
    matches = [0, 0, 0, 0]
    for p in product((-1, 1), repeat=4):
        category = 0
        for i, (a, b, c, d) in enumerate(((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)), 1):
            if p[a] == p[b] and p[c] == p[d] and p[a] != p[c]:
                category = i
        mass = cfn_probability(p, F(1, 2), F(1, 2))
        matches[category] += mass
        if category == 0:
            assert mass == cfn_probability((p[0], p[2], p[1], p[3]), F(1, 2), F(1, 2))
    assert matches == [F(value, 128) for value in EMISSION]


def step(distribution, weights):
    out = defaultdict(int)
    a, b, c, d = weights
    for (i, j, k), mass in distribution.items():
        out[i, j, k] += a * mass
        out[i + 1, j, k] += b * mass
        out[i, j + 1, k] += c * mass
        out[i, j, k + 1] += d * mass
    return out


def winning_probability(distribution, index, length):
    weighted_wins = 0
    for counts, weight in distribution.items():
        score = counts[index]
        if score == max(counts):
            weighted_wins += weight * (6 // counts.count(score))
    return F(weighted_wins, 6 * 128 ** length)


def main():
    site_pattern_check()
    clean = [{(0, 0, 0): 1}]
    for _ in range(30):
        clean.append(step(clean[-1], EMISSION))

    pool_wins = []
    split_wins = []
    for length in range(1, 16):
        mixed = clean[length]
        for _ in range(length):
            mixed = step(mixed, OTHER_EMISSION)
        assert sum(mixed.values()) == 128 ** (2 * length)
        assert winning_probability(mixed, 0, 2 * length) == winning_probability(
            mixed, 1, 2 * length)
        zeta = winning_probability(mixed, 2, 2 * length)
        gamma_short = (3 * winning_probability(clean[length], 0, length) - 1) / 2
        gamma_long = (3 * winning_probability(clean[2 * length], 0, 2 * length) - 1) / 2
        pool_response = (2 * gamma_long + 1) / 3 - zeta
        assert min(pool_response, gamma_short) > 0
        assert pool_response ** 2 != 2 * gamma_short ** 2
        (pool_wins if pool_response ** 2 > 2 * gamma_short ** 2 else split_wins).append(length)

        if length == 1:
            v = F(35, 128)
            assert pool_response == (2 - v) * gamma_short
            assert 2 * v - v * v < 2 * v

    assert pool_wins == list(range(1, 7))
    assert split_wins == list(range(7, 16))
    print("Verified the CFN emission law, 15 exact pooling comparisons, and the one-site tie reversal.")


if __name__ == "__main__":
    main()
