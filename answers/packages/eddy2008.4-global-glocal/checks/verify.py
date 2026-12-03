"""Exact comparison of the profile recursion with the window formulas."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


R = (F(1, 8), F(1, 8), F(3, 4))
P = (F(7, 8), F(1, 16), F(1, 16))
Q = (F(1, 8), F(3, 4), F(1, 8))

FORWARD = tuple((p + q) / (2*r) for p, q, r in zip(P, Q, R))
VITERBI = tuple(max(p, q) / (2*r) for p, q, r in zip(P, Q, R))


def factors(length, n):
    core = 2*n + 1
    p = F(length, length+2)
    r = F(length, length+1)
    placements = length-core+1
    null_length = (1-r) * r**length
    gamma = (1-p)**2 * p**(length-core) / null_length
    return placements, gamma, null_length


def window_odds(word, n, best):
    aggregate = max if best else sum
    odds = VITERBI if best else FORWARD
    m, gamma, _ = factors(len(word), n)
    placements = [
        prod(odds[word[i+2*j+1]] for j in range(n))
        for i in range(m)
    ]
    return gamma * aggregate(placements), aggregate(placements) / m


def generative_mass(word, n, best, glocal):
    length = len(word)
    p = F(length, length+2)

    def combine(a, b):
        return max(a, b) if best else a+b

    @cache
    def suffix(i):
        if i == length:
            return (1-p) if glocal else F(1)
        return p * R[word[i]] * suffix(i+1) if glocal else F(0)

    @cache
    def anchor(block, i):
        if i == length:
            return F(0)
        following = suffix(i+1) if block == n else choice(block, i+1)
        return R[word[i]] * following

    @cache
    def choice(block, i):
        if i == length:
            return F(0)
        return combine(match_b(block, i), delete_b(block, i)) / 2

    @cache
    def match_b(block, i):
        # The emission from B precedes the silent deletion of C.
        return P[word[i]] * anchor(block+1, i+1)

    @cache
    def delete_b(block, i):
        # The silent deletion of B precedes the emission from C.
        return Q[word[i]] * anchor(block+1, i+1)

    @cache
    def prefix(i):
        begin = (1-p) * anchor(0, i)
        if i == length:
            return begin
        return combine(begin, p * R[word[i]] * prefix(i+1))

    return prefix(0) if glocal else anchor(0, 0)


def main():
    assert sum(P) == sum(Q) == sum(R) == 1
    assert FORWARD == (F(4), F(13, 4), F(1, 8))
    assert VITERBI == (F(7, 2), F(3), F(1, 12))
    assert sum(r*x for r, x in zip(R, FORWARD)) == 1
    assert sum(r*x for r, x in zip(R, VITERBI)) == F(7, 8)
    checked = 0
    for n in (1, 2):
        core = 2*n+1
        for length in range(core, core+3):
            m, gamma, null_length = factors(length, n)
            expected_forward = F(0)
            for word in product(range(len(R)), repeat=length):
                residue_mass = prod(R[a] for a in word)
                for best in (False, True):
                    raw, conditioned = window_odds(word, n, best)
                    mass = generative_mass(word, n, best, glocal=True)
                    assert raw * null_length * residue_mass == mass
                    assert conditioned == raw/(m*gamma)
                    if length == core:
                        glob = generative_mass(word, n, best, glocal=False)
                        assert conditioned * residue_mass == glob
                    if not best:
                        expected_forward += conditioned * residue_mass
                    checked += 1
            assert expected_forward == 1
    print(f"Checked {checked} word and score-mode pairs by exact profile recursion")


if __name__ == "__main__":
    main()
