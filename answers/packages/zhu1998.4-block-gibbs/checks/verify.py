"""Exhaust the small full state spaces and verify the exact Gibbs law."""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from block_gibbs import (RowTable, Substitution, block_count, likelihood,
                        pair_count_weights, projection, random_scan_step)


MATRICES = (
    Substitution("ab", ((F(1, 3), F(1, 6)), (F(1, 6), F(1, 3)))),
    Substitution("ab", ((F(1, 2), F(1, 8)), (F(1, 8), F(1, 4)))),
)
MODEL_PRIOR = (F(2, 5), F(3, 5))


def all_ordered(lengths):
    if not any(lengths):
        yield ()
        return
    choices = [row for row, length in enumerate(lengths) if length]
    for width in range(1, len(choices) + 1):
        for rows in combinations(choices, width):
            mask = sum(1 << row for row in rows)
            remaining = tuple(length - (row in rows) for row, length in enumerate(lengths))
            for suffix in all_ordered(remaining):
                yield (mask,) + suffix


def pair_displays(lengths):
    first, second = lengths
    for matches in range(min(lengths) + 1):
        for left in combinations(range(first), matches):
            for right in combinations(range(second), matches):
                display = []
                prev_i = prev_j = -1
                for i, j in zip(left + (first,), right + (second,)):
                    display.extend([1] * (i - prev_i - 1))
                    display.extend([2] * (j - prev_j - 1))
                    if i < first:
                        display.append(3)
                    prev_i, prev_j = i, j
                count = sum(
                    step == 0 or (left[step - 1] + 1, right[step - 1] + 1) != (i, j)
                    for step, (i, j) in enumerate(zip(left, right))
                )
                yield tuple(display), count, tuple(zip(left, right))


def expanded_traceback(table):
    paths = defaultdict(F)

    def recurse(state, tail, mass):
        if state == table.origin:
            paths[tail] += mass
            return
        for predecessor, mask, emission in table.incoming[state]:
            probability = table.sums[predecessor] * emission / table.sums[state]
            recurse(predecessor, (mask,) + tail, mass * probability)

    for state in table.finals:
        mass = table.sums[state] * table.count_weights[state[3]] / table.partition
        recurse(state, (), mass)
    return dict(paths)


def check_space(observed, alignments, weights):
    total = Counter()
    states = [(a, t) for a in alignments for t in range(len(MATRICES))]
    mass = {
        (a, t): MODEL_PRIOR[t] * weights[block_count(a)] * likelihood(MATRICES[t], observed, a)
        for a, t in states
    }
    edges = defaultdict(dict)
    components = len(observed) + 1
    for row in range(len(observed)):
        fibers = defaultdict(set)
        for alignment in alignments:
            fibers[projection(alignment, row)].add(alignment)
        for profile, fiber in fibers.items():
            for index, matrix in enumerate(MATRICES):
                table = RowTable(observed, row, profile, matrix, weights)
                expected = {
                    alignment: weights[block_count(alignment)] * likelihood(matrix, observed, alignment)
                    for alignment in fiber
                }
                assert sum(expected.values()) == table.partition
                probabilities = expanded_traceback(table)
                assert probabilities == {
                    alignment: value / table.partition for alignment, value in expected.items()
                }
                total["exact_row_conditionals"] += 1
                total["traceback_paths"] += len(expected)
                for before in fiber:
                    for after, probability in probabilities.items():
                        target = (after, index)
                        current_edges = edges[(before, index)]
                        current_edges[target] = current_edges.get(target, F(0)) + probability / components
    for alignment in alignments:
        matrix_total = sum(mass[alignment, index] for index in range(len(MATRICES)))
        for before, after in product(range(len(MATRICES)), repeat=2):
            transition = edges[alignment, before]
            transition[alignment, after] = transition.get((alignment, after), F(0)) + (
                mass[alignment, after] / matrix_total / components
            )
    for before, transitions in edges.items():
        assert sum(transitions.values()) == 1 and transitions[before] > 0
        for after, probability in transitions.items():
            assert mass[before] * probability == mass[after] * edges[after][before]
            total["detailed_balance_identities"] += 1
    root = states[0]
    seen = {root}
    pending = [root]
    while pending:
        for following in edges[pending.pop()]:
            if following not in seen:
                seen.add(following)
                pending.append(following)
    assert seen == set(states)
    total["connected_posterior_states"] = len(seen)
    rng = Random(2026)
    current = root
    for _ in range(100):
        current = random_scan_step(observed, *current, MATRICES, MODEL_PRIOR, weights, rng)
        assert current in seen
    total["sampled_transitions"] = 100
    return total


def main():
    total = Counter()
    for matrix in MATRICES:
        for size in range(1, 5):
            assert sum(matrix.emission(column) for column in product("ab", repeat=size)) == 1
            total["column_normalizations"] += 1
    for lengths in product(range(4), repeat=2):
        observed = tuple("aba"[:length] for length in lengths)
        displays = list(pair_displays(lengths))
        counts = Counter(count for _, count, _ in displays)
        chosen_prior = {count: F(1, count + 1) for count in counts}
        weights = pair_count_weights(lengths, chosen_prior)
        assert weights == {count: value / counts[count] for count, value in chosen_prior.items()}
        canonical = {
            path for path in all_ordered(lengths)
            if all((previous, current) != (2, 1) for previous, current in zip(path, path[1:]))
        }
        assert canonical == {path for path, _, _ in displays}
        for path, count, matches in displays:
            assert block_count(path) == count
            for matrix in MATRICES:
                row_indices = tuple(tuple("ab".index(letter) for letter in row) for row in observed)
                background = tuple(sum(row) for row in matrix.joint)
                expected = F(1)
                for row in row_indices:
                    for residue in row:
                        expected *= background[residue]
                for left, right in matches:
                    x, y = row_indices[0][left], row_indices[1][right]
                    expected *= matrix.joint[x][y] / (background[x] * background[y])
                assert expected == likelihood(matrix, observed, path)
                total["source_pair_likelihood_identities"] += 1
        total["pair_count_profiles"] += 1
    observed = ("aba", "aba")
    weights = pair_count_weights((3, 3), {0: F(1, 4), 2: F(3, 4)})
    total.update(check_space(observed, tuple(path for path, k, _ in pair_displays((3, 3))
                                             if k in weights), weights))
    for observed in (("", "a", "b"), ("a", "b", "a"), ("ab", "a", "ba"),
                     ("a", "b", "a", "b")):
        alignments = tuple(all_ordered(tuple(map(len, observed))))
        weights = {count: F(1, count + 1) for count in range(sum(map(len, observed)) + 1)}
        total.update(check_space(observed, alignments, weights))
    print(json.dumps(dict(sorted(total.items())), indent=2))


if __name__ == "__main__":
    main()
