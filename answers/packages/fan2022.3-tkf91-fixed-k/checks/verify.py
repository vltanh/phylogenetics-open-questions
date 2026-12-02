"""Integer checks of the word-coordinate construction and rational length checks."""

from collections import Counter
from fractions import Fraction
from itertools import product


def count_words(row, width):
    return Counter(row[j : j + width] for j in range(len(row) - width + 1))


def retained(row, width, anchor):
    return Counter({word: n for word, n in count_words(row, width).items()
                    if word[-1] != anchor})


def block_family(alphabet, width, letter):
    h = width - 1
    anchor = (letter,) * h
    free = [word for word in product(alphabet, repeat=width) if word[-1] != letter]
    slots = [word[:-1] + (letter,) * (h + 1) for word in free]
    baseline = anchor + sum(slots, ())
    out = {None: baseline + (letter,)}
    for j, word in enumerate(free):
        modified = slots.copy()
        modified[j] = word + anchor
        out[word] = anchor + sum(modified, ())
    return baseline, out


def check_replacements():
    cases = 0
    for q, largest in [(2, 4), (3, 3), (4, 3)]:
        alphabet = range(q)
        for width in range(1, largest + 1):
            h = width - 1
            surrounds = [w for length in range(min(h + 1, 3))
                         for w in product(alphabet, repeat=length)]
            for a in alphabet:
                baseline, changes = block_family(alphabet, width, a)
                assert len(set(changes.values()) | {baseline}) == len(changes) + 1
                for key, new in changes.items():
                    assert new[:h] == baseline[:h]
                    assert new[len(new) - h :] == baseline[len(baseline) - h :]
                    assert len(new) - len(baseline) == int(key is None)
                    increment = Counter() if key is None else Counter([key])
                    for before, after in product(surrounds, repeat=2):
                        default_counts = retained(before + baseline + after, width, a)
                        changed_counts = retained(before + new + after, width, a)
                        assert changed_counts == default_counts + increment
                        cases += 1
                for (key, left), (other, right) in zip(changes.items(), reversed(changes.items())):
                    default_counts = retained(baseline + baseline, width, a)
                    changed_counts = retained(left + right, width, a)
                    assert changed_counts == default_counts + Counter(
                        w for w in (key, other) if w is not None
                    )
                    cases += 1
    return cases


def check_projection():
    examples = 0
    for alphabet, max_length in [(range(2), 8), (range(3), 6), (range(4), 5)]:
        for width in range(1, 5):
            h = width - 1
            fibers = {}
            for length in range(max_length + 1):
                for row in product(alphabet, repeat=length):
                    key = (length, row[:h], row[length - min(length, h) :],
                           tuple(sorted(retained(row, width, 0).items())))
                    assert fibers.setdefault(key, count_words(row, width)) == count_words(row, width)
                    examples += 1
    return examples


def check_length_laws():
    cases = 0
    for mu, u, inv in product([Fraction(1, 2), Fraction(1), Fraction(3, 2)],
                              [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)],
                              [6, 10, 16, 22]):
        delta = Fraction(1, inv)
        lam = mu - delta
        survival = delta * u / (mu - lam * u)
        continuation = lam * (1 - u) / (mu - lam * u)
        assert 0 < survival < 1 and 0 < continuation < 1
        assert survival / (1 - continuation) == u
        ratio = lam / mu
        top = inv ** 2
        lower = 5
        tail = ratio ** (top + 1)
        assert tail <= Fraction(1, 4)
        exact = ratio ** lower - tail
        direct = sum((1 - ratio) * ratio ** m for m in range(lower, top + 1))
        assert exact == direct
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_replacements()} exact anchored replacement checks")
    print(f"{check_projection()} exact coordinate projection checks")
    print(f"{check_length_laws()} rational birth–death means and root-range probabilities")
