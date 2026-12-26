"""Replica exchange for integer-scored polymer alignments. Python standard library only."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
from random import Random


@lru_cache(maxsize=None)
def load_pam250():
    lines = [line.split() for line in Path(__file__).with_name("pam250.txt").read_text().splitlines()
             if line.strip() and not line.startswith("#")]
    return {(row[0], letter): -int(score)
            for row in lines[1:] for letter, score in zip(lines[0], row[1:])}


def columns_to_rows(words, path):
    cursors = [0] * len(words)
    rows = [[] for _ in words]
    for mask in path:
        if type(mask) is not int or not 0 < mask < (1 << len(words)):
            raise ValueError("Each column must contain a nonempty set of input rows")
        for i, word in enumerate(words):
            if mask & (1 << i):
                if cursors[i] == len(word):
                    raise ValueError("The alignment consumes too many symbols in a row")
                rows[i].append(word[cursors[i]])
                cursors[i] += 1
            else:
                rows[i].append("-")
    if any(cursor != len(word) for cursor, word in zip(cursors, words)):
        raise ValueError("The alignment must consume each input word")
    return tuple("".join(row) for row in rows)


def rows_to_columns(words, rows):
    if len(words) != len(rows) or len({len(row) for row in rows}) != 1:
        raise ValueError("The initial alignment must have one equal-width row per sequence")
    if any(row.replace("-", "") != word for row, word in zip(rows, words)):
        raise ValueError("Initial alignment rows must spell the input sequences")
    path = tuple(sum(1 << i for i, value in enumerate(col) if value != "-")
                 for col in zip(*rows))
    if 0 in path:
        raise ValueError("The alignment must omit all-gap columns")
    return path


def gap_state(previous, mask):
    """Previous projected run: 0, singleton/extended first, singleton/extended second."""
    if mask in (1, 2):
        single = 2 * mask - 1
        if previous in (single, single + 1):
            return single + 1, 0
        return single, int(previous in (1, 3))
    return 0, int(previous in (1, 3))


def energy(words, path, substitution, gap, singleton):
    rows = columns_to_rows(words, path)
    score = 0
    for i, row in enumerate(rows):
        for other in rows[i + 1:]:
            run = 0
            for left, right in zip(row, other):
                mask = int(left != "-") + 2 * int(right != "-")
                if not mask:
                    continue
                run, closed = gap_state(run, mask)
                score += (substitution[left, right] if mask == 3 else gap) + singleton * closed
            score += singleton * int(run in (1, 3))
    return score


def proposal(path, rows, position, slot):
    """Decode one position and one of 3*rows+1 slots. Invalid slots yield holding."""
    if position >= len(path):
        return path
    first = path[position]
    if slot < 2 * rows:
        row, order = divmod(slot, 2)
        bit = 1 << row
        rest = first ^ bit
        if not first & bit or not rest:
            return path
        if rest.bit_count() == 1 and bit > rest:
            return path
        split = (rest, bit) if order else (bit, rest)
        return path[:position] + split + path[position + 1:]
    if position + 1 == len(path):
        return path
    second = path[position + 1]
    if slot == 2 * rows:
        if first & second or min(first.bit_count(), second.bit_count()) > 1:
            return path
        return path[:position] + (first | second,) + path[position + 2:]
    bit = 1 << (slot - 2 * rows - 1)
    if not (first ^ second) & bit or not (first ^ bit) or not (second ^ bit):
        return path
    return path[:position] + (first ^ bit, second ^ bit) + path[position + 2:]


def accept(probability, rng):
    return probability >= 1 or rng.randrange(probability.denominator) < probability.numerator


def swap_probability(hot, cold, hot_energy, cold_energy):
    return min(Fraction(1), (Fraction(hot) / Fraction(cold)) ** (cold_energy - hot_energy))


def update_slot(job):
    words, path, score, base, gap, singleton, attempts, rng_state = job
    rng = Random()
    rng.setstate(rng_state)
    changed = 0
    positions, slots = sum(map(len, words)), 3 * len(words) + 1
    for _ in range(attempts):
        if rng.randrange(2) == 0:
            continue
        next_path = proposal(path, len(words), rng.randrange(positions), rng.randrange(slots))
        if next_path == path:
            continue
        next_score = energy(words, next_path, load_pam250(), gap, singleton)
        if accept(base ** (next_score - score), rng):
            path, score = next_path, next_score
            changed += 1
    return path, score, changed, rng.getstate()


def pair_histogram(x, y, substitution, gap, singleton, allow_pair=None):
    """Exact counts by energy. A predicate can exclude diagonal pairs for checks."""
    width = len(x), len(y)
    table = [[Counter() for _ in range(width[1] + 1)] for _ in range(width[0] + 1)]
    table[0][0][0, 0] = 1
    for i in range(width[0] + 1):
        for j in range(width[1] + 1):
            for di, dj in ((1, 0), (0, 1), (1, 1)):
                if i + di > width[0] or j + dj > width[1]:
                    continue
                if di and dj and allow_pair is not None and not allow_pair(x[i], y[j]):
                    continue
                next_cell = table[i + di][j + dj]
                cost = substitution[x[i], y[j]] if di and dj else gap
                for (run, score), count in table[i][j].items():
                    new_run, closed = gap_state(run, di + 2 * dj)
                    next_cell[new_run, score + cost + singleton * closed] += count
    result = Counter()
    for (run, score), count in table[-1][-1].items():
        result[score + singleton * int(run in (1, 3))] += count
    return result


def energy_law(histogram, base):
    if not histogram or any(count <= 0 for count in histogram.values()):
        raise ValueError("The histogram must have positive counts on a nonempty support")
    base = Fraction(base)
    least = min(histogram)
    weights = {value: count * base ** (value - least) for value, count in histogram.items()}
    total = sum(weights.values())
    return {value: mass / total for value, mass in weights.items()}


def average_swap(hot_law, cold_law):
    hot_below = 0
    overlap = 0
    for value, hot_mass in sorted(hot_law.items()):
        overlap += cold_law[value] * (2 * hot_below + hot_mass)
        hot_below += hot_mass
    return overlap


def calibrate(histogram, candidates, target):
    """Fewest rungs of a fixed candidate grid meeting the exact acceptance target."""
    candidates = tuple(map(Fraction, candidates))
    target = Fraction(target)
    validate_bases(candidates)
    if not 0 < target <= 1:
        raise ValueError("The acceptance target must lie in (0,1]")
    laws = [energy_law(histogram, value) for value in candidates]
    current = 0
    selected = [candidates[current]]
    acceptance = []
    while current < len(candidates) - 1:
        lower, upper = current, len(candidates)
        while upper - lower > 1:
            middle = (lower + upper) // 2
            if average_swap(laws[current], laws[middle]) >= target:
                lower = middle
            else:
                upper = middle
        if current == lower:
            raise ValueError("No ladder on this candidate grid reaches the requested acceptance")
        acceptance.append(average_swap(laws[current], laws[lower]))
        current = lower
        selected.append(candidates[current])
    return tuple(selected), tuple(acceptance)


def validate_bases(bases):
    if not bases or any(not 0 < base <= 1 for base in bases):
        raise ValueError("Boltzmann bases must lie in (0,1]")
    if any(a <= b for a, b in zip(bases, bases[1:])):
        raise ValueError("List distinct Boltzmann bases in decreasing order, hot to cold")


def run(words, bases, rounds, steps, seed, workers, gap, singleton, initial=None,
        save_sample=None, burn_in=0, thin=1):
    bases = tuple(map(Fraction, bases))
    validate_bases(bases)
    if len(words) < 2 or not any(words) or any("-" in word for word in words):
        raise ValueError("Supply at least two ungapped input words and at least one residue")
    if any((letter, letter) not in load_pam250() for word in words for letter in word):
        raise ValueError("Input contains a letter absent from PAM250")
    if min(rounds, steps, workers, thin) < 1 or not 0 <= burn_in <= rounds:
        raise ValueError("Use positive rounds, steps, workers and thinning and valid burn-in")
    if min(gap, singleton) < 0:
        raise ValueError("Gap costs must be nonnegative")
    if initial is None:
        initial = tuple(word.ljust(max(map(len, words)), "-") for word in words)
    start = rows_to_columns(words, initial)
    start_score = energy(words, start, load_pam250(), gap, singleton)
    path = [start] * len(bases)
    scores = [start_score] * len(bases)
    labels = list(range(len(bases)))
    origin = [0] * len(bases)
    attempts = [0] * (len(bases) - 1)
    exchanged = [0] * (len(bases) - 1)
    changed = [0] * len(bases)
    rng = Random(seed)
    rng_states = [Random(rng.getrandbits(128)).getstate() for _ in bases]
    best_score, best_path = start_score, start
    executor = ProcessPoolExecutor(max_workers=workers) if workers > 1 else nullcontext()
    with executor as pool:
        mapper = pool.map if pool else map
        for index in range(rounds):
            jobs = [(words, path[i], scores[i], base, gap, singleton, steps, rng_states[i])
                    for i, base in enumerate(bases)]
            for i, result in enumerate(mapper(update_slot, jobs)):
                path[i], scores[i], count, rng_states[i] = result
                changed[i] += count
                if scores[i] < best_score:
                    best_score, best_path = scores[i], path[i]
            for i in range(index % 2, len(bases) - 1, 2):
                j = i + 1
                attempts[i] += 1
                if accept(swap_probability(bases[i], bases[j], scores[i], scores[j]), rng):
                    exchanged[i] += 1
                    path[i], path[j] = path[j], path[i]
                    scores[i], scores[j] = scores[j], scores[i]
                    labels[i], labels[j] = labels[j], labels[i]
            origin[labels[-1]] += 1
            if save_sample and index >= burn_in and (index - burn_in) % thin == 0:
                save_sample({"round": index + 1, "energy": scores[-1],
                             "alignment": columns_to_rows(words, path[-1])})
    return {"bases": [str(base) for base in bases], "rounds": rounds,
            "local_attempts_per_rung": rounds * steps, "local_changes": changed,
            "swap_attempts": attempts, "accepted_swaps": exchanged, "cold_label_visits": origin,
            "cold_energy": scores[-1], "cold_alignment": columns_to_rows(words, path[-1]),
            "best_round_endpoint_energy": best_score,
            "best_round_endpoint_alignment": columns_to_rows(words, best_path)}


def fraction_list(text):
    return tuple(Fraction(item) for item in text.split(","))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sequences", nargs="+")
    parser.add_argument("--bases", type=fraction_list, default=fraction_list("1,3/4,1/2"))
    parser.add_argument("--target", type=Fraction, help="Use --bases as an exact calibration grid")
    parser.add_argument("--gap", type=int, default=3)
    parser.add_argument("--singleton", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=40)
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--initial", nargs="+")
    parser.add_argument("--samples", type=Path, help="Write sampled cold alignments as JSON Lines")
    parser.add_argument("--burn-in", type=int, default=0)
    parser.add_argument("--thin", type=int, default=1)
    args = parser.parse_args()
    words = tuple(word.upper() for word in args.sequences)
    bases = args.bases
    predicted = None
    try:
        if args.target is not None:
            if len(words) != 2:
                raise ValueError("Exact ladder calibration requires two sequences")
            histogram = pair_histogram(*words, load_pam250(), args.gap, args.singleton)
            bases, predicted = calibrate(histogram, bases, args.target)
        initial = tuple(word.upper() for word in args.initial) if args.initial else None
        with args.samples.open("x") if args.samples else nullcontext() as stream:
            def save(record):
                stream.write(json.dumps(record) + "\n")
            result = run(words, bases, args.rounds, args.steps, args.seed, args.workers,
                         args.gap, args.singleton, initial, save if stream else None,
                         args.burn_in, args.thin)
    except (KeyError, OSError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    if predicted is not None:
        result["stationary_swap_probabilities"] = [float(probability) for probability in predicted]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
