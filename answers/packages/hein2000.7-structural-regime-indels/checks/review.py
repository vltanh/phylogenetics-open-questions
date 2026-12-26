"""Check synthetic variable-length marked word rates and finite tree pruning."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

import verify as subject


def weight(word, length):
    categories = [category for category, _ in word]
    chain = subject.state_prior[categories[0]] if word else F(1)
    for left, right in zip(categories, categories[1:]):
        chain *= subject.transition[left][right]
    for category, token in word:
        chain *= subject.emission[category][token]
    return length(len(word)) * chain


def rates_from_mass(word, length):
    """Use full word masses as conditional weights and reverse birth flows."""
    out = defaultdict(F)
    source = weight(word, length)
    for j in range(len(word) + 1):
        for mark in subject.marks:
            dest = word[:j] + (mark,) + word[j:]
            out[dest] += subject.death[mark[0]] * weight(dest, length) / source
    for j, (category, token) in enumerate(word):
        out[word[:j] + word[j + 1:]] += subject.death[category]
        fixed_token_words = [word[:j] + ((k, token),) + word[j+1:] for k in range(2)]
        weights = [weight(candidate, length) for candidate in fixed_token_words]
        flipped = word[:j] + ((category, 1-token),) + word[j+1:]
        out[fixed_token_words[1-category]] += subject.switch * weights[1-category] / sum(weights)
        out[flipped] += subject.sub_scale[category] * subject.emission[category][1-token]
    return out


def check_models():
    for word in subject.words_through(3):
        assert rates_from_mass(word, subject.length_mass) == subject.rates(word)
    nu = F(5, 4)
    # The Poisson normalizing constant cancels in each birth rate and flux ratio.
    length = lambda n: nu**n / factorial(n)
    mean = sum(p * d for p, d in zip(subject.state_prior, subject.death))
    for n in range(4):
        actual_flux = F(0)
        for word in subject.words_of(n):
            source = weight(word, length)
            for dest, rate in rates_from_mass(word, length).items():
                assert source * rate == weight(dest, length) * rates_from_mass(dest, length)[word]
                if len(dest) == n + 1:
                    actual_flux += source * rate
        assert actual_flux == length(n + 1) * (n + 1) * mean


def check_nested_pruning():
    t = F(1, 50)
    rows, _ = subject.cut_rows(1, t)
    words = tuple(rows)
    leaves = ((), (0,), (1,))
    for a, b, c in product(leaves, repeat=3):
        # Branches root-to-node and root-to-c, then node-to-a and node-to-b.
        filtered = {target: [word for word in words if subject.observed(word) == target]
                    for target in (a, b, c)}
        inner = {
            x: sum(rows[x][u] for u in filtered[a]) * sum(rows[x][v] for v in filtered[b])
            for x in words
        }
        pruned = sum(
            subject.mass(r) * sum(rows[r][x] * inner[x] for x in words)
            * sum(rows[r][w] for w in filtered[c])
            for r in words
        )
        assigned = sum(
            subject.mass(r) * rows[r][x] * rows[x][u] * rows[x][v] * rows[r][w]
            for r, x, u, v, w in product(words, words, filtered[a], filtered[b], filtered[c])
        )
        assert pruned == assigned


if __name__ == "__main__":
    check_models()
    check_nested_pruning()
    print("Whole-word balance, geometric and Poisson flux, and nested pruning checks passed")
