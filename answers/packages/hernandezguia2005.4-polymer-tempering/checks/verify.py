"""Exact checks for the moves, polymer histogram, exchange and gate."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, groupby, product
from pathlib import Path
import json
import subprocess
import sys

from temper import (average_swap, calibrate, columns_to_rows, energy, energy_law, load_pam250,
                    pair_histogram, proposal, rows_to_columns, run, swap_probability)


def all_paths(lengths):
    if not any(lengths):
        yield ()
        return
    for mask in range(1, 1 << len(lengths)):
        remaining = tuple(size - int(bool(mask & (1 << row))) for row, size in enumerate(lengths))
        if min(remaining) >= 0:
            for suffix in all_paths(remaining):
                yield (mask,) + suffix


def reference_neighbors(path, rows):
    result = set()
    for i, mask in enumerate(path):
        for bit in (1 << row for row in range(rows)):
            rest = mask - bit
            if mask & bit and rest:
                result.add(path[:i] + (bit, rest) + path[i + 1:])
                result.add(path[:i] + (rest, bit) + path[i + 1:])
        if i + 1 < len(path):
            next_mask = path[i + 1]
            if not (mask & next_mask) and min(mask.bit_count(), next_mask.bit_count()) == 1:
                result.add(path[:i] + (mask + next_mask,) + path[i + 2:])
            for bit in (1 << row for row in range(rows)):
                if mask & bit and not next_mask & bit and mask != bit:
                    result.add(path[:i] + (mask - bit, next_mask + bit) + path[i + 2:])
                if next_mask & bit and not mask & bit and next_mask != bit:
                    result.add(path[:i] + (mask + bit, next_mask - bit) + path[i + 2:])
    return result


def verify_moves():
    total = 0
    for lengths in ((0, 2), (2, 2), (2, 1, 2), (2, 2, 2)):
        paths = tuple(all_paths(lengths))
        seen = {paths[0]}
        queue = [paths[0]]
        for path in queue:
            for nxt in reference_neighbors(path, len(lengths)) - seen:
                seen.add(nxt)
                queue.append(nxt)
        assert seen == set(paths)
        for path in paths:
            targets = Counter(proposal(path, len(lengths), i, slot)
                              for i in range(sum(lengths))
                              for slot in range(3 * len(lengths) + 1))
            assert targets.pop(path, 0) > 0
            assert targets == Counter(reference_neighbors(path, len(lengths)))
            assert all(path in reference_neighbors(neighbor, len(lengths)) for neighbor in targets)
            total += len(targets)
    return total


def direct_energy(words, path, gap, singleton):
    aligned = columns_to_rows(words, path)
    total = 0
    for first, second in combinations(aligned, 2):
        projection = [(a, b) for a, b in zip(first, second) if (a, b) != ("-", "-")]
        total += sum(gap if "-" in col else load_pam250()[col] for col in projection)
        for pair, run in groupby(projection, lambda col: tuple(char == "-" for char in col)):
            if any(pair) and len(list(run)) == 1:
                total += singleton
    return total


def verify_scoring():
    total = 0
    for words in (("", "AW"), ("WAA", "AAW"), ("AWAA", "AWA"), ("AW", "AWA", "GA")):
        paths = tuple(all_paths(tuple(map(len, words))))
        for gap, single in product((0, 3), (0, 2, 4)):
            expected = Counter()
            for path in paths:
                cost = direct_energy(words, path, gap, single)
                assert energy(words, path, load_pam250(), gap, single) == cost
                assert rows_to_columns(words, columns_to_rows(words, path)) == path
                expected[cost] += 1
                total += 1
            if len(words) == 2:
                assert pair_histogram(*words, load_pam250(), gap, single) == expected
    return total


def position_kernel(path, energy_by_path, base):
    targets = reference_neighbors(path, 2)
    weights = {y: min(Q(1), base**(energy_by_path[y] - energy_by_path[path])) / (2 * 7 * 4)
               for y in targets}
    weights[path] = 1 - sum(weights.values())
    return weights


def verify_product_stationarity():
    words = "WA", "AW"
    states = tuple(all_paths((2, 2)))
    scores = {state: direct_energy(words, state, 3, 2) for state in states}
    bases = (Q(1), Q(3, 4), Q(1, 2))
    unnormalized = {paths: product_weight(paths, scores, bases)
                    for paths in product(states, repeat=len(bases))}
    unchanged = defaultdict(Q)
    for paths, mass in unnormalized.items():
        kernels = [position_kernel(path, scores, base) for path, base in zip(paths, bases)]
        for choices in product(*(kernel.items() for kernel in kernels)):
            target = tuple(path for path, _ in choices)
            probabilities = tuple(probability for _, probability in choices)
            unchanged[target] += mass * probabilities[0] * probabilities[1] * probabilities[2]
    assert unchanged == unnormalized
    for i in (0, 1):
        j = i + 1
        for paths, mass in unnormalized.items():
            other = list(paths)
            other[i], other[j] = other[j], other[i]
            sw = swap_probability(bases[i], bases[j], scores[paths[i]], scores[paths[j]])
            rev = swap_probability(bases[i], bases[j], scores[paths[j]], scores[paths[i]])
            assert mass * sw == unnormalized[tuple(other)] * rev
    return len(unnormalized)


def product_weight(paths, scores, bases):
    weight = Q(1)
    for path, base in zip(paths, bases):
        weight *= base**scores[path]
    return weight


def verify_calibration():
    candidates = tuple(Q(i, 10) for i in range(10, 1, -1))
    checked = 0
    for x, y in (("WAA", "AAW"), ("AAAW", "WAWA"), ("", "W")):
        hist = pair_histogram(x, y, load_pam250(), 3, 2)
        laws = [energy_law(hist, base) for base in candidates]
        rates = {}
        for i, j in combinations(range(len(candidates)), 2):
            actual = average_swap(laws[i], laws[j])
            direct = sum(p * q * swap_probability(candidates[i], candidates[j], a, b)
                         for a, p in laws[i].items() for b, q in laws[j].items())
            assert actual == direct
            rates[i, j] = actual
        for target in (Q(1, 5), Q(1, 2), Q(3, 4), Q(9, 10), Q(99, 100), Q(1)):
            distances = [0]
            for j in range(1, len(candidates)):
                possible = [distances[i] + 1 for i in range(j)
                            if distances[i] is not None and rates[i, j] >= target]
                distances.append(min(possible, default=None))
            try:
                grid, acceptance = calibrate(hist, candidates, target)
            except ValueError:
                assert distances[-1] is None
            else:
                assert len(grid) - 1 == distances[-1]
                assert min(acceptance) >= target
                assert grid[0] == candidates[0] and grid[-1] == candidates[-1]
            checked += 1
    return checked


def registers(x, y, path):
    aligned = columns_to_rows((x, y), path)
    columns = list(zip(*aligned))
    return columns.count(("A", "A")), columns.count(("W", "W"))


def verify_gate():
    x, y = "WWAAAA", "AAAAWW"
    paths = tuple(all_paths((6, 6)))
    facts = {path: registers(x, y, path) for path in paths}
    for path, (a, w) in facts.items():
        assert a * w == 0
        assert energy((x, y), path, load_pam250(), 3, 0) == 36 - 8 * a - 23 * w
        if a:
            assert all(facts[neighbor][1] == 0 for neighbor in reference_neighbors(path, 2))
    assert sum(w == 2 for _, w in facts.values()) == 1
    ratios = []
    for n in (1, 2, 4, 8, 16, 24):
        x, y = "W" * n + "A" * (2 * n), "A" * (2 * n) + "W" * n
        law = pair_histogram(x, y, load_pam250(), 3, 0, lambda a, b: (a, b) != ("W", "W"))
        ratios.append(Q(law[18 * n], sum(law.values())))
    assert all(first > second for first, second in zip(ratios, ratios[1:]))
    return len(paths), [f"{float(value):.6g}" for value in ratios]


def verify_parallel_execution():
    words, bases = ("WAA", "AAW", "AWA"), (Q(1), Q(3, 4), Q(1, 2))
    records = []
    one = run(words, bases, 20, 10, 17, 1, 3, 2, save_sample=records.append, burn_in=3, thin=4)
    two = run(words, bases, 20, 10, 17, 2, 3, 2)
    assert one == two and [sample["round"] for sample in records] == [4, 8, 12, 16, 20]
    executable = Path(__file__).with_name("temper.py")
    done = subprocess.run([sys.executable, str(executable), "WAA", "AAW", "--bases",
                           "1,19/20,9/10,17/20,4/5", "--target", "3/5", "--rounds", "4"],
                          check=True, capture_output=True, text=True)
    result = json.loads(done.stdout)
    assert all(Q(value) >= Q(3, 5) for value in result["stationary_swap_probabilities"])
    assert result["rounds"] == 4


if __name__ == "__main__":
    print(f"Checked reversible local proposals on {verify_moves()} directed edges")
    print(f"Checked {verify_scoring()} path scores against independent projected scoring")
    print(f"Checked exact product stationarity on {verify_product_stationarity()} configurations")
    print(f"Checked {verify_calibration()} ladder calibrations against a shortest-path oracle")
    paths, ratios = verify_gate()
    print(f"Checked the gate on {paths} paths and counted six uniform gate fractions: {ratios}")
    verify_parallel_execution()
    print("Matched serial and two-worker runs and exercised the calibrated CLI")
