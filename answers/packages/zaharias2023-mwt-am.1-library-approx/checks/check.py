#!/usr/bin/env python3
"""Exact small-instance checks for backbone-library trace approximation."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random


def project_backbone(sequences, random):
    """Align sampled sequences, respecting their order of original columns."""
    columns = []
    remaining = {label: list(sites) for label, sites in sequences.items() if sites}
    while remaining:
        selected = [label for label in remaining if random.randrange(2)]
        if not selected:
            selected = [random.choice(tuple(remaining))]
        columns.append([(row, rep, remaining[row, rep].pop(0)) for row, rep in selected])
        remaining = {label: sites for label, sites in remaining.items() if sites}
    return columns


def witnesses(backbone):
    for column in backbone:
        for left, right in combinations(sorted(column), 2):
            if left[0] != right[0]:
                yield ((left[0], left[2]), (right[0], right[2])), left[1], right[1]


def expected_score(weighted_witnesses, reps, chosen):
    total = Fraction()
    for (left, right), left_rep, right_rep, weight in weighted_witnesses:
        left_factor = (int(chosen[left[0]] == left_rep) if left[0] in chosen
                       else Fraction(1, reps[left[0]]))
        right_factor = (int(chosen[right[0]] == right_rep) if right[0] in chosen
                        else Fraction(1, reps[right[0]]))
        total += weight * left_factor * right_factor
    return total


def choose_representatives(backbone, witnesses_in_backbone, reps, weights):
    weighted_witnesses = [(*occurrence, weights[occurrence[0]])
                          for occurrence in witnesses_in_backbone]
    floor = expected_score(weighted_witnesses, reps, {})
    chosen = {}
    for group, choices in reps.items():
        choice = max(range(choices),
                     key=lambda c: expected_score(weighted_witnesses, reps, {**chosen, group: c}))
        chosen[group] = choice
    trace = [[(row, site) for row, rep, site in column if chosen[row] == rep]
             for column in backbone]
    return floor, [sorted(column) for column in trace if column]


def fill_trace(partial, lengths):
    trace = []
    next_site = [0] * len(lengths)
    for column in partial:
        for row, site in column:
            assert site >= next_site[row]
            trace.extend([[(row, missing_site)] for missing_site in range(next_site[row], site)])
            next_site[row] = site + 1
        trace.append(column)
    for row, width in enumerate(lengths):
        trace.extend([[(row, site)] for site in range(next_site[row], width)])
    return trace


def score(trace, weights):
    return sum(weights[edge] for column in trace for edge in combinations(column, 2))


def exact_trace(marked, weights):
    @lru_cache(None)
    def best(progress):
        active = [i for i, sites in enumerate(marked) if progress[i] < len(sites)]
        if not active:
            return 0, ()
        value, trace = -1, ()
        for size in range(1, len(active) + 1):
            for rows in combinations(active, size):
                column = tuple((row, marked[row][progress[row]]) for row in rows)
                successor = tuple(count + (row in rows) for row, count in enumerate(progress))
                remaining_score, remaining_trace = best(successor)
                candidate = score([column], weights) + remaining_score
                if candidate > value:
                    value, trace = candidate, (column,) + remaining_trace
        return value, trace
    return best((0,) * len(marked))


def main():
    rng = Random(7023)
    nonempty = 0
    for _ in range(120):
        lengths = [rng.randint(1, 4) for _ in range(rng.randint(2, 4))]
        libraries = []
        for _ in range(rng.randint(1, 4)):
            reps = {i: rng.randint(1, 3) for i in range(len(lengths))}
            sequences = {(i, r): [j for j in range(width) if rng.randrange(3)]
                         for i, width in enumerate(lengths) for r in range(reps[i])}
            backbone = project_backbone(sequences, rng)
            wb = list(witnesses(backbone))
            libraries.append((backbone, reps, wb, Counter(edge for edge, *_ in wb)))

        weights = Counter()
        for _, _, _, wb in libraries:
            weights.update(wb)
        total = sum(weights.values())
        if not total:
            continue
        nonempty += 1
        envelope_sum = 0
        scores = []
        exact_local_scores = []
        for backbone, reps, occurrences, wb in libraries:
            cap = max((reps[a[0]] * reps[b[0]] for a, b in wb), default=0)
            envelope_sum += cap
            lower, partial = choose_representatives(backbone, occurrences, reps, weights)
            result = score(fill_trace(partial, lengths), weights)
            assert result >= lower
            assert cap * lower >= sum(weights[edge] * count for edge, count in wb.items())
            scores.append(result)
            marked = [set() for _ in lengths]
            for edge in wb:
                for row, site in edge:
                    marked[row].add(site)
            _, projected = exact_trace([sorted(sites) for sites in marked], wb)
            exact_local_scores.append(score(fill_trace(projected, lengths), weights))

        assert envelope_sum * max(scores) >= sum(weight**2 for weight in weights.values())
        global_opt, _ = exact_trace([list(range(width)) for width in lengths], weights)
        assert len(libraries) * max(exact_local_scores) >= global_opt
    print(f"Verified both library guarantees on {nonempty} nonempty exact fixtures.")


if __name__ == "__main__":
    main()
