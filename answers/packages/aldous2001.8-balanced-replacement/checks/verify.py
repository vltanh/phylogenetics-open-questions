"""Compute exact conditional fixation tails and replay the finite checks."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod
import json
from pathlib import Path


def fixing_counts(n, max_down):
    """Yield the number of successful count paths at each downward count."""
    current = [0] * n
    current[1] = 1
    for _ in range(max_down + 1):
        following = [0] * n
        for k in range(1, n):
            if k < n - 1:
                current[k + 1] += current[k]
            if k > 1:
                following[k - 1] += current[k]
        yield current[n - 1]
        current = following


def fixation_probability(n, up):
    if up == Fraction(1, 2):
        return Fraction(1, n)
    ratio = (1 - up) / up
    return (1 - ratio) / (1 - ratio**n)


def lower_tail(n, fitness, max_down):
    up = fitness / (1 + fitness)
    edge_product = up * (1 - up)
    cumulative = sum(count * edge_product**down
                     for down, count in enumerate(fixing_counts(n, max_down)))
    return up ** (n - 1) * cumulative / fixation_probability(n, up)


def enumerated_count_paths(n, max_steps):
    """Independently list paths by replacement direction, including failures."""
    def visit(path):
        if path[-1] in (0, n):
            yield path
        elif len(path) <= max_steps:
            for step in (-1, 1):
                yield from visit(path + (path[-1] + step,))

    return visit((1,))


def path_weight(path, up):
    weight = Fraction(1)
    for prior, next_count in zip(path, path[1:]):
        weight *= up[prior] if next_count > prior else 1 - up[prior]
    return weight


def downcrossings(n, path):
    return tuple(sum((prior, next_count) == (j + 1, j)
                     for prior, next_count in zip(path, path[1:]))
                 for j in range(1, n - 1))


def check_count_paths():
    enumerated = tail_checks = ratio_checks = 0
    for n in range(2, 10):
        max_down = 5
        counts = [0] * (max_down + 1)
        neutral = {k: Fraction(1, 2) for k in range(1, n)}
        for c in map(Fraction, ["1/3", 1, 5]):
            tilted = {k: (k + c + 1) / (2 * (k + c)) for k in range(1, n)}
            for path in enumerated_count_paths(n, n - 1 + 2 * max_down):
                neutral_weight = path_weight(path, neutral)
                alternative = path_weight(path, tilted)
                assert alternative / neutral_weight == (path[-1] + c) / (1 + c)
                if path[-1] == n:
                    down = downcrossings(n, path)
                    weight = prod(tilted[k] for k in range(1, n))
                    for j, count in enumerate(down, start=1):
                        theta = tilted[j] * (1 - tilted[j + 1])
                        assert theta == Fraction(1, 4)
                        weight *= theta**count
                    assert weight == alternative
                    if c == 1:
                        counts[sum(down)] += 1
                ratio_checks += 1
        assert counts == list(fixing_counts(n, max_down))
        enumerated += sum(counts)
        for d in range(max_down + 1):
            values = []
            for ratio in map(Fraction, [1, "6/5", "3/2", 2, 4]):
                tail = lower_tail(n, ratio, d)
                up = ratio / (1 + ratio)
                direct = sum(path_weight(path, {k: up for k in range(1, n)})
                             for path in enumerated_count_paths(n, n - 1 + 2 * d)
                             if path[-1] == n) / fixation_probability(n, up)
                assert tail == direct
                assert tail == lower_tail(n, 1 / ratio, d)
                values.append(tail)
                tail_checks += 1
            if n == 2:
                assert values == [Fraction(1)] * len(values)
            else:
                assert all(first < second for first, second in zip(values, values[1:]))
    return enumerated, tail_checks, ratio_checks


def canonical_shape(paths):
    """Read the unranked shape from extant binary lineage paths."""
    if len(paths) == 1:
        return "L"
    branches = [[path[1:] for path in paths if path.startswith(side)] for side in "01"]
    children = sorted(canonical_shape(branch) for branch in branches if branch)
    if len(children) == 1:
        return children[0]
    return "(" + "".join(children) + ")"


def marked_schedule_shapes(n, schedule):
    """Enumerate eligible ordered replacement identities forward."""
    states = {("",) + (None,) * (n - 1): Fraction(1)}
    histories = 1
    for donor_marked, victim_marked in schedule:
        updated = defaultdict(Fraction)
        for tips, weight in states.items():
            eligible = [(u, v) for u, v in product(range(n), repeat=2) if u != v
                        and (tips[u] is not None) == donor_marked
                        and (tips[v] is not None) == victim_marked]
            assert eligible
            for u, v in eligible:
                next_tips = list(tips)
                if donor_marked:
                    next_tips[u], next_tips[v] = tips[u] + "0", tips[u] + "1"
                else:
                    next_tips[v] = None
                updated[tuple(next_tips)] += weight / len(eligible)
                histories += 1
        states = updated
    result = defaultdict(Fraction)
    for tips, weight in states.items():
        result[canonical_shape([tip for tip in tips if tip is not None])] += weight
    return dict(result), histories


def yule_shapes(n):
    states = {("",): Fraction(1)}
    for k in range(1, n):
        updated = defaultdict(Fraction)
        for paths, weight in states.items():
            for split, tip in enumerate(paths):
                new_paths = paths[:split] + (tip + "0",) + paths[split + 1:] + (tip + "1",)
                updated[new_paths] += weight / k
        states = updated
    result = defaultdict(Fraction)
    for paths, weight in states.items():
        result[canonical_shape(paths)] += weight
    return dict(result)


def check_shapes():
    up = (True, False)
    down = (False, True)
    marked = (True, True)
    unmarked = (False, False)
    cases = [
        (4, [up] * 3),
        (4, [up, marked, unmarked, down, up, up, up]),
        (4, [unmarked, up, up, marked, up]),
        (5, [up, up, down, up, up]),
        (5, [up, marked, up, unmarked, up]),
    ]
    explored = 0
    for n, schedule in cases:
        measured, histories = marked_schedule_shapes(n, schedule)
        descendants = 1 + schedule.count(up) - schedule.count(down)
        assert measured == yule_shapes(descendants)
        explored += histories
    return len(cases), explored


def check_hazards():
    checks = 0
    for n in range(2, 12):
        for k, c in product(range(1, n), map(Fraction, ["1/7", 1, 3])):
            crossing_pairs = k * (n - k)
            same_pairs = k * (k - 1) + (n - k) * (n - k - 1)
            increase = (k + c + 1) / (k + c)
            decrease = (k + c - 1) / (k + c)
            assert increase > 1 > decrease > 0
            assert same_pairs + crossing_pairs * (increase + decrease) == n * (n - 1)
            checks += 1
    return checks


def check():
    enumerated, tails, ratios = check_count_paths()
    schedules, states = check_shapes()
    assert lower_tail(10, Fraction(1), 0) == Fraction(5, 256)
    return {
        "enumerated_successful_count_paths": enumerated,
        "finite_tail_and_reciprocity_checks": tails,
        "full_path_weight_ratio_checks": ratios,
        "fixed_schedule_shape_cases": schedules,
        "forward_identity_branches": states,
        "harmonic_event_rate_checks": check_hazards(),
        "example_N10_D0_neutral_tail": "5/256",
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("richness", nargs="?", type=int)
    parser.add_argument("downward_changes", nargs="?", type=int)
    parser.add_argument("--fitness", type=Fraction, default=Fraction(1))
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        result = check()
        reference = json.loads(Path(__file__).with_name("results.json").read_text())
        assert result == reference
        print(json.dumps(result, indent=2))
    elif (args.richness is not None and args.richness >= 2 and
          args.downward_changes is not None and args.downward_changes >= 0 and
          args.fitness > 0):
        tail = lower_tail(args.richness, args.fitness, args.downward_changes)
        print(json.dumps({"exact_tail": str(tail), "decimal_tail": float(tail)}, indent=2))
    else:
        parser.error("provide richness >= 2, nonnegative downward changes, and positive fitness")


if __name__ == "__main__":
    main()
