"""Replay the alignment gadget and the finite-chain comparison with rational arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb

WORST, GUIDE, BEST = range(3)
CHOICES = (WORST, GUIDE, BEST)
TARGET = (F(1, 10), F(3, 10), F(3, 5))


def alignment(choice, rows, blocks):
    """Each emitted column contains explicit (row, residue-index) coordinates."""
    columns = [tuple((row, 0) for row in range(rows))]
    for block in range(blocks):
        for offset in CHOICES:
            bottom = (1, 3 * block + offset + 1)
            column = ((0, block + 1), bottom) if choice == offset else (bottom,)
            columns.append(column)
    return columns


def pair_set(columns):
    return {pair for col in columns for pair in combinations(col, 2)}


def sp_error(estimated, truth):
    return (F(len(truth - estimated), len(truth)) + F(len(estimated - truth), len(estimated))) / 2


def exact_wsum(counts, rows, blocks):
    """Build emitted-state edges and maximize integer weighted-column score."""
    columns = Counter()
    edges = defaultdict(set)
    for choice, count in enumerate(counts):
        if not count:
            continue
        state = (0,) * rows
        for column in alignment(choice, rows, blocks):
            after = list(state)
            for row, residue in column:
                assert after[row] == residue
                after[row] += 1
            successor = tuple(after)
            columns[column] += count
            edges[state].add((successor, column))
            state = successor
    frontier = {(0,) * rows: (0, {()})}
    for state in sorted(edges, key=sum):
        previous_score, histories = frontier[state]
        for successor, column in edges[state]:
            score = previous_score + len(column) * columns[column]
            choices = histories
            if len(column) == 2 and successor[0] > 1 and column[0][0] == 0:
                index = (column[1][1] - 1) % 3
                choices = {history + (index,) for history in histories}
            old_score, old_histories = frontier.get(successor, (-1, set()))
            if score > old_score:
                frontier[successor] = (score, choices)
            elif score == old_score:
                frontier[successor] = (score, old_histories | choices)
    last = max(frontier, key=sum)
    return frontier[last][1]


def visit_counts(rate, burn, samples):
    states = {(WORST, (0, 0, 0)): F(1)}
    for step in range(burn + samples):
        updated = defaultdict(F)
        for (state, counts), mass in states.items():
            for next_state, p in enumerate(TARGET):
                weight = rate * p + (1 - rate if state == next_state else 0)
                if not weight:
                    continue
                next_counts = list(counts)
                if step >= burn:
                    next_counts[next_state] += 1
                updated[next_state, tuple(next_counts)] += mass * weight
        states = updated
    assert sum(states.values()) == 1
    distribution = defaultdict(F)
    for (_, counts), probability in states.items():
        distribution[counts] += probability
    return distribution


def extreme_match_probabilities(rate, burn, samples):
    minimum = maximum = F(0)
    for counts, probability in visit_counts(rate, burn, samples).items():
        modal_probabilities = [p for j, p in enumerate(TARGET) if counts[j] == max(counts)]
        minimum += probability * min(modal_probabilities)
        maximum += probability * max(modal_probabilities)
    return minimum, maximum


def main():
    graph_cases = 0
    for rows in (4, 9, 32):
        for blocks in (1, 2, 3):
            plans = [pair_set(alignment(choice, rows, blocks)) for choice in CHOICES]
            for i in CHOICES:
                for j in CHOICES:
                    expected = 0 if i == j else F(blocks, comb(rows, 2) + blocks)
                    assert sp_error(plans[i], plans[j]) == expected
            for size in range(1, 9):
                for worst in range(size + 1):
                    for guide in range(size + 1 - worst):
                        counts = (worst, guide, size - worst - guide)
                        all_paths = exact_wsum(counts, rows, blocks)
                        modes = {choice for choice in CHOICES if counts[choice] == max(counts)}
                        assert len(all_paths) == len(modes) ** blocks
                        assert all(len(path) == blocks and set(path) <= modes for path in all_paths)
                        graph_cases += 1

    comparison_cases = 0
    for burn in (0, 1, 3):
        for samples in range(3, 17):
            _, slow_max = extreme_match_probabilities(F(1, 10 * (burn + samples)), burn, samples)
            fast_min, _ = extreme_match_probabilities(F(1), burn, samples)
            assert slow_max < TARGET[GUIDE] < fast_min
            comparison_cases += 1

    for size in [*range(3, 65), 500, 1000]:
        majority = sum(
            comb(size, k) * F(3, 5) ** k * F(2, 5) ** (size - k)
            for k in range(size // 2 + 1, size + 1)
        )
        assert majority > F(2, 5)

    assert F("0.527") - F("0.097") == F(430, 1000)
    assert F("0.107") - F("0.029") == F(78, 1000)
    assert F("0.066") - F("0.099") == -F(33, 1000)
    print(f"{graph_cases} weighted-emitted-graph cases and {comparison_cases} paired slow/fast risk bounds passed.")


if __name__ == "__main__":
    main()
