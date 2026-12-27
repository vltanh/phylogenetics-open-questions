"""Check integer layout weights against independent rational HMM recursions."""

from fractions import Fraction as F
from functools import cache
from itertools import product


def parameters(n, length, q):
    a = 2 + q / (1 - q)
    p = length / (length + a)
    r = F(length, length + 1)
    fragment = F(2, n * (n + 1))
    gamma = (1 - q) * (1 - p) ** 2 * p**length / ((1 - r) * r**length)
    return p, r, fragment, gamma


def mask(left, right):
    return ((1 << (right - left)) - 1) << left


def layout_odds(n, length, q):
    """Yield union, one path odds, and collapsed odds with background emissions."""
    p, _, fragment, gamma = parameters(n, length, q)

    def visit(position, covered, path, forward):
        for left in range(position, length):
            for right in range(left + 1, min(left + n, length) + 1):
                width = right - left
                domain = fragment / p**width
                union = covered | mask(left, right)
                child_path = path * domain
                child_forward = forward * domain * (n - width + 1)
                yield union, child_path, child_forward
                if q:
                    factor = q * (1 - p)
                    yield from visit(right, union, child_path * factor, child_forward * factor)

    yield from visit(0, 0, gamma, gamma)


def state_recursion(n, word, q, epsilon, aggregator):
    """Compute raw probability using individual query fragment start and end choices."""
    length = len(word)
    p, r, entry, _ = parameters(n, length, q)

    @cache
    def flank(position, state):
        if state == "suffix":
            return (1 - p) * (p / 2) ** (length - position)
        if position == length:
            return F(0)
        skip = p / 2 * flank(position + 1, state)
        enter = (1 - p) * fragment(position)
        return aggregator((skip, enter))

    @cache
    def fragment(position):
        paths = (
            entry * match(position, start, stop)
            for start in range(n)
            for stop in range(start, n)
        )
        return aggregator(paths)

    @cache
    def match(position, current, stop):
        if position == length:
            return F(0)
        emitted = (1 + epsilon * word[position]) / 2
        if current < stop:
            return emitted * match(position + 1, current + 1, stop)
        terminate = (1 - q) * flank(position + 1, "suffix")
        repeat = q * flank(position + 1, "linker")
        return emitted * aggregator((terminate, repeat))

    null = (1 - r) * (r / 2) ** length
    return flank(0, "prefix") / null


def check():
    profiles = word_modes = moment_checks = 0
    for q, n, length in product((F(0), F(1, 2)), (1, 2, 4, 7), range(1, 7)):
        profiles += 1
        weights = {}
        largest_path = {}
        for union, individual, collapsed in layout_odds(n, length, q):
            weights[union] = weights.get(union, F(0)) + collapsed
            largest_path[union] = max(largest_path.get(union, F(0)), individual)
        length_ratio = sum(weights.values())
        lengths = [union.bit_count() for union in weights]
        assert max(lengths) == (min(n, length) if q == 0 else length)
        assert state_recursion(n, (1,) * length, q, F(0), sum) == length_ratio

        for epsilon in (F(0), F(1, 41), F(2, 5)):
            null_first = null_second = F(0)
            for word in product((-1, 1), repeat=length):
                multiplier = {
                    union: value_for_word(word, union, epsilon) for union in weights
                }
                forward = sum(weights[union] * value for union, value in multiplier.items())
                viterbi = max(largest_path[union] * value for union, value in multiplier.items())
                assert forward == state_recursion(n, word, q, epsilon, sum)
                assert viterbi == state_recursion(n, word, q, epsilon, max)
                word_modes += 2
                odds = forward / length_ratio
                null_first += odds
                null_second += odds**2
            null_first /= 2**length
            null_second /= 2**length
            pair_moment = sum(
                w1 * w2 * (1 + epsilon**2) ** ((u1 & u2).bit_count())
                for u1, w1 in weights.items()
                for u2, w2 in weights.items()
            ) / length_ratio**2
            assert null_first == 1
            assert null_second == pair_moment <= (1 + epsilon**2) ** length
            moment_checks += 1
    print(f"Checked {profiles} profile settings, {word_modes} word-score identities, "
          f"and {moment_checks} normalized second moments.")


def value_for_word(word, union, epsilon):
    odds = F(1)
    for t, sign in enumerate(word):
        if (union >> t) & 1:
            odds *= 1 + epsilon * sign
    return odds


if __name__ == "__main__":
    check()
