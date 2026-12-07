"""Exact fixed-window entropy objectives, optimizers, and exhaustive checks."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from json import dumps
from math import lcm, prod


@lru_cache(maxsize=None)
def entropy_factor(counts, scale):
    """Return 2**(scale * Shannon entropy) without computing logarithms."""
    total = sum(counts)
    if not total:
        return Fraction(1)
    return Fraction(
        total**scale,
        prod(count ** (count * (scale // total)) for count in counts if count),
    )


def column_score(counts, rows, scale, *, presence):
    occupied = sum(counts)
    factor = entropy_factor(tuple(counts), scale)
    if presence:
        factor *= entropy_factor((occupied, rows - occupied), scale)
    return factor


def profile(rows, width, alphabet):
    counts = [Counter(row[column] for row in rows) for column in range(width)]
    return [[column[base] for base in alphabet] for column in counts]


def singleton_tables(fixed, width, alphabet, *, presence, allow_empty):
    score = []
    rows = len(fixed) + 1
    scale = lcm(*range(1, rows + 1))
    for counts in profile(fixed, width, alphabet):
        by_letter = {"-": None}
        if allow_empty or sum(counts):
            by_letter["-"] = column_score(counts, rows, scale, presence=presence)
        for index, letter in enumerate(alphabet):
            updated = counts.copy()
            updated[index] += 1
            by_letter[letter] = column_score(updated, rows, scale, presence=presence)
        score.append(by_letter)
    return score


def best_row(word, tables):
    """Banded multiplicative minimum and one traceback."""
    width = len(tables)
    size = len(word)
    gaps = width - size
    if gaps < 0:
        return None
    previous = {0: Fraction(1)}
    trace = []
    for column, table in enumerate(tables, start=1):
        layer = {}
        incoming = {}
        for used in range(max(0, column - gaps), min(size, column) + 1):
            candidates = []
            if used in previous and table["-"] is not None:
                candidates.append((previous[used] * table["-"], False))
            if used and used - 1 in previous:
                candidates.append((previous[used - 1] * table[word[used - 1]], True))
            if candidates:
                layer[used], incoming[used] = min(candidates)
        previous = layer
        trace.append(incoming)
    if size not in previous:
        return None
    used = size
    aligned = []
    for incoming in reversed(trace):
        consumes = incoming[used]
        aligned.append(word[used - 1] if consumes else "-")
        used -= consumes
    return previous[size], "".join(reversed(aligned))


def gap_probabilities(word, tables):
    """Total rational path weight and gap probabilities at scale lcm(1..r)."""
    width = len(tables)
    size = len(word)
    gaps = width - size
    if gaps < 0:
        return None

    def edges(column, used):
        table = tables[column]
        if column - used < gaps and table["-"] is not None:
            yield used, 1 / table["-"], True
        if used < size:
            yield used + 1, 1 / table[word[used]], False

    forward = [{0: Fraction(1)}]
    for column in range(width):
        next_mass = defaultdict(Fraction)
        for used, mass in forward[-1].items():
            for target, weight, _ in edges(column, used):
                next_mass[target] += mass * weight
        forward.append(next_mass)
    total = forward[-1].get(size, 0)
    if not total:
        return None
    backward = {size: Fraction(1)}
    probabilities = []
    for column in reversed(range(width)):
        previous_mass = defaultdict(Fraction)
        gap_mass = Fraction(0)
        for used, prefix in forward[column].items():
            for target, weight, is_gap in edges(column, used):
                tail = weight * backward.get(target, 0)
                previous_mass[used] += tail
                if is_gap:
                    gap_mass += prefix * tail
        probabilities.append(gap_mass / total)
        backward = previous_mass
    return total, tuple(reversed(probabilities))


def best_block(fixed, words, width, alphabet, *, presence=False, allow_empty=False):
    """Column-layer DP when a small batch of rows may move together."""
    lengths = tuple(map(len, words))
    if any(length > width for length in lengths):
        return None
    base_index = {base: index for index, base in enumerate(alphabet)}
    number_of_rows = len(fixed) + len(words)
    scale = lcm(*range(1, number_of_rows + 1))
    profile_counts = profile(fixed, width, alphabet)
    advances = list(product((0, 1), repeat=len(words)))
    previous = {(0,) * len(words): Fraction(1)}
    trace = []
    for column, fixed_counts in enumerate(profile_counts, start=1):
        layer = {}
        incoming = {}
        for used, previous_score in previous.items():
            for advance in advances:
                target = tuple(i + move for i, move in zip(used, advance))
                if any(
                    new > length or length - new > width - column
                    for new, length in zip(target, lengths)
                ):
                    continue
                counts = fixed_counts.copy()
                for word, index, move in zip(words, used, advance):
                    if move:
                        counts[base_index[word[index]]] += 1
                if not allow_empty and not sum(counts):
                    continue
                candidate = previous_score * column_score(
                    counts, number_of_rows, scale, presence=presence
                )
                if target not in layer or candidate < layer[target]:
                    layer[target] = candidate
                    incoming[target] = (used, advance)
        previous = layer
        trace.append(incoming)
    if lengths not in previous:
        return None
    used = lengths
    reversed_rows = [[] for _ in words]
    for incoming in reversed(trace):
        predecessor, advance = incoming[used]
        for row, word, index, move in zip(reversed_rows, words, predecessor, advance):
            row.append(word[index] if move else "-")
        used = predecessor
    return previous[lengths], tuple("".join(reversed(row)) for row in reversed_rows)


def embeddings(word, width):
    for positions in combinations(range(width), len(word)):
        row = ["-"] * width
        for position, letter in zip(positions, word):
            row[position] = letter
        yield "".join(row)


def score_alignment(rows, width, alphabet, *, presence, allow_empty):
    factors = []
    scale = lcm(*range(1, len(rows) + 1))
    for column in zip(*rows):
        counts = [column.count(base) for base in alphabet]
        if not allow_empty and not sum(counts):
            return None
        factors.append(column_score(counts, len(rows), scale, presence=presence))
    assert len(factors) == width
    return prod(factors, start=Fraction(1))


def brute_force(fixed, words, width, alphabet, **options):
    candidates = (
        score_alignment(fixed + moving, width, alphabet, **options)
        for moving in product(*(embeddings(word, width) for word in words))
    )
    return min((value for value in candidates if value is not None), default=None)


def brute_probabilities(fixed, word, width, alphabet, **options):
    weighted = []
    for aligned in embeddings(word, width):
        factor = score_alignment(fixed + (aligned,), width, alphabet, **options)
        if factor is not None:
            weighted.append((aligned, 1 / factor))
    if not weighted:
        return None
    total = sum(weight for _, weight in weighted)
    marginal = tuple(
        sum(weight for aligned, weight in weighted if aligned[column] == "-") / total
        for column in range(width)
    )
    return total, marginal


def is_subsequence(word, candidate):
    remaining = iter(candidate)
    return all(any(next_letter == letter for next_letter in remaining) for letter in word)


def binary_words(maximum_length):
    return tuple(
        "".join(word)
        for length in range(maximum_length + 1)
        for word in product("AC", repeat=length)
    )


def validate():
    single, block, scl = 0, 0, 0
    for width in range(5):
        for fixed in product("AC-", repeat=width):
            fixed = ("".join(fixed),)
            for presence, allow_empty in product((False, True), repeat=2):
                options = dict(presence=presence, allow_empty=allow_empty)
                tables = singleton_tables(fixed, width, "AC", **options)
                for word in binary_words(width):
                    actual = best_row(word, tables)
                    expected = brute_force(fixed, (word,), width, "AC", **options)
                    assert (None if actual is None else actual[0]) == expected
                    assert gap_probabilities(word, tables) == brute_probabilities(
                        fixed, word, width, "AC", **options
                    )
                    if actual is not None:
                        value, aligned = actual
                        assert aligned.replace("-", "") == word
                        assert score_alignment(fixed + (aligned,), width, "AC", **options) == value
                    single += 1

    for width in range(4):
        for fixed in product("AC-", repeat=width):
            fixed = ("".join(fixed),)
            for presence, allow_empty in product((False, True), repeat=2):
                options = dict(presence=presence, allow_empty=allow_empty)
                for words in product(binary_words(min(2, width)), repeat=2):
                    actual = best_block(fixed, words, width, "AC", **options)
                    expected = brute_force(fixed, words, width, "AC", **options)
                    assert (None if actual is None else actual[0]) == expected
                    if actual is not None:
                        value, rows = actual
                        assert tuple(row.replace("-", "") for row in rows) == words
                        assert score_alignment(fixed + rows, width, "AC", **options) == value
                    block += 1

    for words in product(binary_words(2), repeat=3):
        for width in range(sum(map(len, words)) + 1):
            actual = best_block((), words, width, "AC")
            pure = actual is not None and actual[0] == 1
            common = any(
                all(is_subsequence(word, candidate) for word in words)
                for candidate in binary_words(width)
                if len(candidate) == width
            )
            assert pure == common
            scl += 1

    rows = ("-A-", "-AA", "AC-")
    words = tuple(row.replace("-", "") for row in rows)
    options = dict(presence=False, allow_empty=False)
    current = score_alignment(rows, 3, "AC", **options)
    assert current == Fraction(729, 16)
    for index, word in enumerate(words):
        tables = singleton_tables(rows[:index] + rows[index + 1 :], 3, "AC", **options)
        assert best_row(word, tables)[0] == current
    joint = best_block(rows[2:], words[:2], 3, "AC", **options)
    assert joint == (1, ("--A", "A-A"))
    long_tables = singleton_tables(("A" * 1000,), 1000, "AC", presence=True, allow_empty=False)
    long_value = best_row("A" * 995, long_tables)
    assert long_value is not None and long_value[0] == 4**5
    return {
        "singleton_optima": single,
        "singleton_partitions_and_marginals": single,
        "two_row_block_optima": block,
        "supersequence_equivalences": scl,
        "singleton_trap": {"alignment": rows, "factor": str(current), "pair_factor": str(joint[0])},
        "long_window": {"columns": 1000, "word_length": 995, "band_states": 996 * 6},
    }


if __name__ == "__main__":
    print(dumps(validate(), indent=2))
