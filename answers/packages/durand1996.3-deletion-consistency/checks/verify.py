"""Check the deletion, finite Bayes-risk and alignment identities exactly."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod


def subsets(n):
    return tuple(
        tuple(site for site in range(n) if mask & (1 << site))
        for mask in range(1 << n)
    )


def observation(word, embedding):
    return "".join(word[site] for site in embedding)


def assert_injective_cases():
    total = Counter()
    for length in range(1, 5):
        all_embeddings = subsets(length)
        for letters in product("abc", repeat=length):
            word = "".join(letters)
            inverse = defaultdict(list)
            for embedding in all_embeddings:
                inverse[observation(word, embedding)].append(embedding)
            assert all(len(fiber) == 1 for fiber in inverse.values()) == (
                len(set(letters)) == length
            )
            for letter in set(letters):
                count = word.count(letter)
                if count < 2:
                    continue
                singleton = inverse[letter]
                assert len(singleton) == count
                for retention in (Fraction(1, 2), Fraction(2, 3)):
                    deletion = 1 - retention
                    a = sum(retention ** len(s) * deletion ** (length - len(s))
                            for s in singleton)
                    q = [retention * deletion ** (length - 1) / a for _ in singleton]
                    rho = sum(x * x for x in q)
                    assert a * a * min(rho, 1 - rho) == (
                        count * retention ** 2 * deletion ** (2 * length - 2)
                    )
                    total["closed_form_repeated_letter_bounds"] += 1
            total["full_support_ancestor_words"] += 1
    return total


def assert_finite_bayes_bound():
    total = Counter()
    for probabilities in ((Fraction(1, 2), Fraction(1, 2)),
                          (Fraction(1, 3), Fraction(2, 3)),
                          (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6))):
        q = probabilities
        rho = sum(x * x for x in q)
        e = min(rho, 1 - rho)
        for m in range(2, 5):
            pairs = tuple(combinations(range(m), 2))
            draws = {
                state: (prod(q[x] for x in state),
                        tuple(state[i] == state[j] for i, j in pairs))
                for state in product(range(len(q)), repeat=m)
            }
            for guess in product((False, True), repeat=len(pairs)):
                losses = {
                    state: sum(x != y for x, y in zip(guess, truth))
                    for state, (_, truth) in draws.items()
                }
                expected = sum(draws[state][0] * error for state, error in losses.items())
                assert expected >= e * comb(m, 2)
                total["finite_bayes_risk_predictions"] += 1
                for state, old_error in losses.items():
                    for row, other in product(range(m), range(len(q))):
                        updated = state[:row] + (other,) + state[row + 1:]
                        assert abs(old_error - losses[updated]) <= m - 1
                        total["single_row_sensitivity_checks"] += 1
    return total


@cache
def all_displays(lengths):
    if not any(lengths):
        return ((),)
    available = tuple(row for row, length in enumerate(lengths) if length)
    return tuple(
        (column,) + tail
        for column in subsets(len(lengths))
        if column and set(column).issubset(available)
        for tail in all_displays(tuple(n - (row in column) for row, n in enumerate(lengths)))
    )


def true_display(embeddings, length):
    return tuple(
        column for site in range(length)
        if (column := tuple(row for row, mask in enumerate(embeddings) if site in mask))
    )


def homology(display, row_count):
    consumed = [0] * row_count
    paired = set()
    for column in display:
        paired.update(combinations(((row, consumed[row]) for row in column), 2))
        for row in column:
            consumed[row] += 1
    return paired


def assert_display_identities():
    total = Counter()
    for length, row_count in ((2, 2), (2, 3), (3, 2)):
        for embeddings in product(subsets(length), repeat=row_count):
            truth = true_display(embeddings, length)
            true_pairs = homology(truth, row_count)
            candidates = all_displays(tuple(map(len, embeddings)))
            optimum = len(true_pairs)
            for display in candidates:
                proposed = homology(display, row_count)
                signed = sum(
                    1 if embeddings[i][a] == embeddings[j][b] else -1
                    for (i, a), (j, b) in proposed
                )
                error = len(true_pairs ^ proposed)
                assert optimum - signed == error
                if error == 0 and any(len(row) == length for row in embeddings):
                    assert display == truth
                for factor in (Fraction(9, 10), Fraction(1, 2), Fraction(1, 8)):
                    assert (Fraction(2) ** (row_count * signed) >=
                            factor * Fraction(2) ** (row_count * optimum)) == (
                                Fraction(2) ** (-row_count * error) >= factor
                            )
                    total["fixed_factor_score_checks"] += 1
                total["display_score_identities"] += 1
            for split in range(1, row_count):
                groups = (set(range(split)), set(range(split, row_count)))
                divided = tuple(
                    restriction for group in groups for column in truth
                    if (restriction := tuple(row for row in column if row in group))
                )
                lost = sum(
                    sum(site in embeddings[i] for i in groups[0]) *
                    sum(site in embeddings[j] for j in groups[1])
                    for site in range(length)
                )
                assert len(homology(divided, row_count) ^ true_pairs) == lost
                total["split_score_identities"] += 1
    return total


if __name__ == "__main__":
    results = assert_injective_cases() + assert_finite_bayes_bound() + assert_display_identities()
    print(json.dumps(dict(sorted(results.items())), indent=2))
