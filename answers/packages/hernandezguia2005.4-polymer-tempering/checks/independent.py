"""Exact checks of replica exchange on finite synthetic alignment states."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product

from temper import (
    average_swap, calibrate, columns_to_rows, energy, energy_law, pair_histogram,
    proposal, run, swap_probability,
)


def alignments(lengths):
    if not any(lengths):
        yield ()
        return
    for mask in range(1, 1 << len(lengths)):
        after = tuple(length - ((mask >> row) & 1) for row, length in enumerate(lengths))
        if min(after) >= 0:
            for tail in alignments(after):
                yield (mask, *tail)


def literal_energy(words, path, substitution, gap, singleton):
    characters = tuple(iter(word) for word in words)
    columns = [tuple(next(chars) if mask & (1 << i) else None
                     for i, chars in enumerate(characters)) for mask in path]
    result = 0
    for i, j in ((i, j) for i in range(len(words)) for j in range(i + 1, len(words))):
        pairs = [(col[i], col[j]) for col in columns if col[i] is not None or col[j] is not None]
        for position, (x, y) in enumerate(pairs):
            if x is not None and y is not None:
                result += substitution[x, y]
                continue
            index = 0 if x is None else 1
            is_isolated = (
                (position == 0 or pairs[position - 1][index] is not None) and
                (position == len(pairs) - 1 or pairs[position + 1][index] is not None)
            )
            result += gap + (singleton if is_isolated else 0)
    return result


def test_full_sweep():
    words = ("x", "y")
    substitution = {("x", "y"): -2}
    states = tuple(alignments(tuple(map(len, words))))
    score = {p: literal_energy(words, p, substitution, 2, 3) for p in states}
    assert all(score[p] == energy(words, p, substitution, 2, 3) for p in states)
    assert pair_histogram(*words, substitution, 2, 3) == Counter(score.values())
    bases = (Q(1), Q(4, 5), Q(2, 3))
    masses = [{x: b ** score[x] for x in states} for b in bases]
    laws = [{x: w / sum(row.values()) for x, w in row.items()} for row in masses]
    joint = {start: laws[0][start[0]] * laws[1][start[1]] * laws[2][start[2]]
             for start in product(states, repeat=len(bases))}
    for i, j in ((0, 1), (1, 2)):
        pushed = defaultdict(Q)
        predicted = 0
        for row, mass in joint.items():
            swapped = list(row)
            swapped[i], swapped[j] = row[j], row[i]
            ratio = joint[tuple(swapped)] / mass
            accept = min(Q(1), ratio)
            assert accept == swap_probability(bases[i], bases[j], score[row[i]], score[row[j]])
            pushed[row] += mass * (1 - accept)
            pushed[tuple(swapped)] += mass * accept
            predicted += mass * accept
        assert pushed == joint
        counts = Counter(score.values())
        assert predicted == average_swap(energy_law(counts, bases[i]), energy_law(counts, bases[j]))

    width, slots = sum(map(len, words)), 3 * len(words) + 1
    for rung in range(len(bases)):
        result = defaultdict(Q)
        for old, old_mass in laws[rung].items():
            result[old] += old_mass / 2
            for pos, slot in product(range(width), range(slots)):
                new = proposal(old, len(words), pos, slot)
                accept = min(Q(1), laws[rung][new] / old_mass)
                result[new] += old_mass * accept / (2 * width * slots)
                result[old] += old_mass * (1 - accept) / (2 * width * slots)
        assert result == laws[rung]
    tied = {0: 3}
    assert average_swap(energy_law(tied, 1), energy_law(tied, Q(1, 2))) == 1
    assert calibrate(tied, (1, Q(3, 4), Q(1, 2)), 1) == ((1, Q(1, 2)), (1,))


def test_projected_gaps():
    words = ("xy", "z", "xz")
    substitution = {(a, b): 4 if a != b else -3 for a in "xyz" for b in "xyz"}
    for path in alignments(tuple(map(len, words))):
        assert literal_energy(words, path, substitution, 2, 5) == energy(
            words, path, substitution, 2, 5)
    for illegal in ((0, 3), (7,), (1, 1, 2)):
        try:
            columns_to_rows(("x", "y"), illegal)
        except ValueError:
            pass
        else:
            raise AssertionError("Accepted a column outside the legal alignment state space")


def test_exact_api():
    # The PAM250 integration fixture uses artificial symbol strings.
    options = ("AW", "WA"), (1, 0.75), 3, 3, 12, 1, 2, 0
    assert run(*options) == run(options[0], (Q(1), Q(3, 4)), *options[2:])
    assert isinstance(swap_probability(1, Q(1, 2), 3, 0), Q)
    assert all(isinstance(w, Q) for w in energy_law({0: 1, 1: 2}, 1).values())


if __name__ == "__main__":
    test_full_sweep()
    test_projected_gaps()
    test_exact_api()
    print("Exact local and swap stationarity, gap projection and rational inputs passed.")
