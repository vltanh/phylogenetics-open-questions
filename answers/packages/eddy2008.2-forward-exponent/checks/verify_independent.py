"""Check padded, ungapped and tilted models on abstract binary words."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod


BACKGROUND = (F(1, 2), F(1, 2))
BIASED = (F(1, 8), F(7, 8))
CONTINUE = F(4, 5)


def raw_layout_odds(word, odds, q):
    length = len(word)
    p = F(length, length + 2 + q / (1 - q))
    r = F(length, length + 1)
    first_factor = (1 - q) * (1 - p)**2 * p**length / ((1 - r) * r**length)
    repeat_factor = q * (1 - p)

    @cache
    def suffix(start):
        total = F(0)
        for left in range(start, length):
            for right in range(left + 1, length + 1):
                total += odds(word[left:right]) * (1 + repeat_factor * suffix(right)) / p**(right - left)
        return total

    return first_factor * suffix(0)


def fragment_law(matches, bias_insert, word):
    weights = []
    for first in range(len(matches)):
        for last in range(first, len(matches)):
            count = len(word) - (last - first + 1)
            if count < 0:
                continue
            profiles = list(matches[first:last + 1])
            if bias_insert and first == 0 and last > first:
                if count == 0:
                    mass = F(1, 2)
                else:
                    mass = F(1, 10) * CONTINUE**(count - 1)
                profiles[1:1] = [BIASED] * count
            elif count == 0:
                mass = F(1)
            else:
                continue
            weights.append(mass * prod(p[a] for p, a in zip(profiles, word, strict=True)))
    return sum(weights, F(0)) / comb(len(matches) + 1, 2)


def generative_word_mass(matches, bias_insert, word, q):
    """Sum prefix, inter-domain and suffix paths that emit the entire word."""
    length = len(word)
    p = F(length, length + 2 + q / (1 - q))
    def background_mass(n):
        return (1 - p) * (p / 2)**n

    @cache
    def fragment(first, last, node, offset):
        if node == last:
            if offset == length:
                return ()
            return ((offset + 1, matches[node][word[offset]]),)
        if offset == length:
            return ()
        tails = []
        mass = matches[node][word[offset]]
        if bias_insert and first == node == 0:
            tails.extend((end, mass * value / 2)
                         for end, value in fragment(first, last, node + 1, offset + 1))
            inserted = F(1, 2) * mass
            for after in range(offset + 2, length + 1):
                inserted *= BIASED[word[after - 1]]
                tails.extend((end, inserted * (1 - CONTINUE) * value)
                             for end, value in fragment(first, last, node + 1, after))
                inserted *= CONTINUE
        else:
            tails.extend((end, mass * value)
                         for end, value in fragment(first, last, node + 1, offset + 1))
        return tuple(tails)

    @cache
    def begin(offset):
        mass = F(0)
        for first in range(len(matches)):
            for last in range(first, len(matches)):
                for end, probability in fragment(first, last, first, offset):
                    rest = (1 - q) * background_mass(length - end)
                    rest += q * sum(background_mass(i - end) * begin(i)
                                    for i in range(end, length))
                    mass += probability * rest
        return mass / comb(len(matches) + 1, 2)

    return sum(background_mass(i) * begin(i) for i in range(length))


def check_models():
    instances = (
        ((BIASED, BIASED), True),
        ((BIASED, BIASED, BACKGROUND, BACKGROUND), True),
        (((F(1), F(0)), BACKGROUND, BIASED), False),
    )
    for matches, bias_insert in instances:
        for q in (F(0), F(1, 2)):
            for length in range(1, 7):
                odds_table = []
                alt_mass = []
                r = F(length, length + 1)
                for word in product(range(2), repeat=length):
                    odds = raw_layout_odds(
                        word, lambda w: 2**len(w) * fragment_law(matches, bias_insert, w), q
                    )
                    alternative = generative_word_mass(matches, bias_insert, word, q)
                    assert alternative == odds * (1 - r) * (r / 2)**length
                    odds_table.append(odds)
                    alt_mass.append(alternative)
                mean = sum(odds_table) / 2**length
                assert mean > 0
                assert [odds / (mean * 2**length) for odds in odds_table] == [
                    mass / sum(alt_mass) for mass in alt_mass
                ]


def check_tilt():
    for length in (1, 4, 12, 40):
        total = F(0)
        for first_count in range(length + 1):
            ratio = F(7, 5)**first_count * F(1, 5)**(length - first_count)
            null = F(comb(length, first_count), 2**length)
            tilted = comb(length, first_count) * F(49, 50)**first_count * F(1, 50)**(length - first_count)
            assert tilted == null * ratio**2
            total += tilted
        assert total == 1


if __name__ == "__main__":
    check_models()
    check_tilt()
    print("Exact padded, ungapped, conditional and tilted laws passed.")
