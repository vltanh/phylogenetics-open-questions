"""Finite exact checks for the coordinates, anchored blocks and example laws."""

from collections import Counter
from fractions import Fraction
from itertools import product


def counts(row, width):
    return Counter(row[j : j + width] for j in range(len(row) - width + 1))


def retained(row, width, anchor=0):
    return Counter({word: n for word, n in counts(row, width).items() if word[-1] != anchor})


def check_coordinates():
    checked = 0
    for alphabet_size, max_length in [(2, 8), (3, 6), (4, 5)]:
        for length in range(max_length + 1):
            for width in range(1, 6):
                h = width - 1
                fibers = {}
                for row in product(range(alphabet_size), repeat=length):
                    key = (row[:h], row[length - min(length, h) :],
                           tuple(sorted(retained(row, width).items())))
                    complete = counts(row, width)
                    assert fibers.setdefault(key, complete) == complete
                    checked += 1
    return checked


def block_family(alphabet_size, width, rows, anchor):
    alphabet = range(alphabet_size)
    h = width - 1
    words = [word for word in product(alphabet, repeat=width) if word[-1] != anchor]
    prefix = (anchor,) * h
    default_slots = [word[:-1] + (anchor,) * (h + 1) for word in words]
    original_row = prefix + sum(default_slots, ())
    base = (original_row,) * rows
    changes = {}
    for row, index in product(range(rows), range(len(words))):
        changed_slots = default_slots.copy()
        changed_slots[index] = words[index] + prefix
        updated = list(base)
        updated[row] = prefix + sum(changed_slots, ())
        changes[row, words[index]] = tuple(updated)
    return base, changes


def board_counts(board, width, anchor):
    return Counter({(i, word): n for i, row in enumerate(board)
                    for word, n in retained(row, width, anchor).items()})


def concatenate(*boards):
    return tuple(sum(parts, ()) for parts in zip(*boards))


def check_blocks():
    substitutions = 0
    adjacent_pairs = 0
    for alphabet_size, width, rows, anchor in [
        (2, 1, 2, 0), (3, 2, 2, 0), (4, 3, 3, 0), (4, 2, 2, 2)
    ]:
        base, changes = block_family(alphabet_size, width, rows, anchor)
        h = width - 1
        left = tuple(tuple((i + j + 1) % alphabet_size for j in range(width + 1))
                     for i in range(rows))
        right = tuple(tuple((i + 2 * j + 1) % alphabet_size for j in range(width + 2))
                      for i in range(rows))
        baseline = board_counts(concatenate(left, base, right), width, anchor)
        for coord, alternative in changes.items():
            for x, y in zip(base, alternative):
                assert len(x) == len(y)
                assert x[:h] == y[:h] and x[len(x) - h :] == y[len(y) - h :]
            actual = board_counts(concatenate(left, alternative, right), width, anchor)
            assert actual == baseline + Counter([coord])
            substitutions += 1
        doubled = board_counts(concatenate(left, base, base, right), width, anchor)
        for coord, rhs in zip(changes, reversed(changes)):
            actual = board_counts(concatenate(left, changes[coord], changes[rhs], right),
                                  width, anchor)
            assert actual == doubled + Counter([coord, rhs])
            adjacent_pairs += 1
    return substitutions, adjacent_pairs


def tree_site_law(path_parents, decays):
    """Four-state JC on a topologically ordered fixed quartet."""
    masses = {}
    for column in product(range(4), repeat=4):
        mass = Fraction(0)
        for ancestors in product(range(4), repeat=3):
            states = ancestors + column
            term = Fraction(1, 4)
            for child, (parent, decay) in enumerate(zip(path_parents, decays), start=1):
                term *= decay * (states[parent] == states[child]) + (1 - decay) / 4
            mass += term
        masses[column] = mass
    return masses


def check_jc():
    first = tree_site_law((0, 0, 1, 1, 2, 2), (Fraction(1, 2),) * 6)
    second = tree_site_law((0, 0, 1, 2, 1, 2), (Fraction(1, 3),) * 6)
    assert first != second
    for law in [first, second]:
        assert len(law) == 4 ** 4 and all(p > 0 for p in law.values())
        assert sum(law.values()) == 1
        for row, letter in product(range(4), repeat=2):
            assert sum(p for c, p in law.items() if c[row] == letter) == Fraction(1, 4)
    return len(first) + len(second)


if __name__ == "__main__":
    print(f"{check_coordinates()} exact word-count projections")
    blocks, pairs = check_blocks()
    print(f"{blocks} unit block replacements and {pairs} adjacent pairs")
    print(f"{check_jc()} exact positive quartet site masses and common row marginals")
