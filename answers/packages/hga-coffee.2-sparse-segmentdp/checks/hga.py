"""Reference HGA-COFFEE generation with deterministic parallel trials."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from random import Random

from scoring import Alignment, Library, Score, columns, fitness, rows, segment_dp, validate


@dataclass(frozen=True)
class Individual:
    alignment: Alignment
    score: Score


@dataclass(frozen=True)
class Settings:
    seed: int = 19
    crossover: Fraction = Fraction(9, 10)
    two_cuts: Fraction = Fraction(1, 2)
    shuffle: Fraction = Fraction(1, 2)
    segment: Fraction = Fraction(4, 5)

    def __post_init__(self):
        if any(not 0 <= p <= 1 for p in (self.crossover, self.two_cuts, self.shuffle, self.segment)):
            raise ValueError("Operator probabilities must be between zero and one")


@dataclass(frozen=True)
class Trial:
    crossover: Individual | None
    shuffle: Individual | None
    segment: Individual | None


def coin(rng, probability):
    return rng.randrange(probability.denominator) < probability.numerator


def positional_cuts(a, b, cuts):
    """Translate a column cut of a into cuts after the same prefix residues in b."""
    result = []
    for left, right in zip(rows(a), rows(b)):
        positions = [0] + [k for k, r in enumerate(right, 1) if r]
        result.append(tuple(positions[sum(r > 0 for r in left[:cut])] for cut in cuts))
    return tuple(result)


def piece_rows(a, cuts):
    result = [[] for _ in range(len(cuts[0]) + 1)]
    for row, row_cuts in zip(rows(a), cuts):
        boundaries = (0, *row_cuts, len(row))
        for block, x, y in zip(result, boundaries, boundaries[1:]):
            block.append(row[x:y])
    return tuple(tuple(block) for block in result)


def joined_pieces(pieces):
    result = []
    for piece in pieces:
        width = max(map(len, piece))
        result.extend(columns(tuple(r + (0,) * (width - len(r)) for r in piece)))
    return tuple(result)


def crossover_children(a, b, cuts):
    left = piece_rows(a, (cuts,) * len(a[0]))
    right = piece_rows(b, positional_cuts(a, b, cuts))
    return (joined_pieces(tuple(x if k % 2 == 0 else y for k, (x, y) in enumerate(zip(left, right)))),
            joined_pieces(tuple(y if k % 2 == 0 else x for k, (x, y) in enumerate(zip(left, right)))))


def shuffle_child(a, pivot_row, pivot_residue, library):
    original = rows(a)
    reference = original[pivot_row].index(pivot_residue)
    neighbors = library.links.get((pivot_row, pivot_residue), {})
    shifts = tuple(reference - row.index(neighbors[i]) if i in neighbors else 0
                   for i, row in enumerate(original))
    first = min(shifts)
    last = max(shifts)
    return columns(tuple((0,) * (s - first) + row + (0,) * (last - s)
                         for row, s in zip(original, shifts)))


def make_trial(library, settings, pool, generation, attempt, sparse):
    rng = Random(f"{settings.seed}:{generation}:{attempt}")
    cap = 2 * max(library.lengths)

    def tournament():
        return max((pool[rng.randrange(len(pool))], pool[rng.randrange(len(pool))]),
                   key=lambda item: fitness(item.score))

    def scored(a):
        return Individual(a, library.score(a))

    swapped = shuffled = improved = None
    a, b = tournament(), tournament()
    if len(a.alignment) >= 2 and coin(rng, settings.crossover):
        k = 2 if len(a.alignment) >= 3 and coin(rng, settings.two_cuts) else 1
        cuts = tuple(sorted(rng.sample(range(1, len(a.alignment)), k)))
        choices = (scored(c) for c in crossover_children(a.alignment, b.alignment, cuts) if len(c) <= cap)
        swapped = max(choices, key=lambda c: fitness(c.score), default=None)
    if swapped is not None and coin(rng, settings.shuffle):
        row = rng.randrange(len(library.lengths))
        residue = rng.randint(1, library.lengths[row])
        child = shuffle_child(swapped.alignment, row, residue, library)
        if len(child) <= cap:
            shuffled = scored(child)
    parent = tournament()
    if len(parent.alignment) >= 2 and coin(rng, settings.segment):
        width = rng.randint(2, min(60, len(parent.alignment)))
        left = rng.randrange(len(parent.alignment) - width + 1)
        right = left + width
        k = rng.randint(1, min(2, len(library.lengths) - 1))
        group = frozenset(rng.sample(range(len(library.lengths)), k))
        removed = parent.alignment[left:right]
        _, inserted = segment_dp(removed, group, library, sparse)
        child = parent.alignment[:left] + inserted + parent.alignment[right:]
        if len(child) <= cap:
            score = (library.splice_score(parent.score, removed, inserted) if sparse
                     else library.score(child))
            improved = Individual(child, score)
    return Trial(swapped, shuffled, improved)


@dataclass(frozen=True)
class Generation:
    population: tuple[Individual, ...]
    admissions: tuple[tuple[int, str], ...]
    attempted: int
    evaluated: int
    complete: bool


_worker = None


def initialize(library, settings, pool, generation, sparse):
    global _worker
    _worker = library, settings, pool, generation, sparse


def evaluate(attempt):
    library, settings, pool, generation, sparse = _worker
    return make_trial(library, settings, pool, generation, attempt, sparse)


def next_generation(library, settings, pool, generation, workers, batch, budget, sparse):
    if workers < 1 or batch < 1 or budget < 0:
        raise ValueError("Workers and batch must be positive and budget nonnegative")
    capacity = len(pool)
    elites = max(1, capacity // 10)
    committed = sorted(pool, key=lambda c: fitness(c.score), reverse=True)[:elites]
    seen = {item.alignment for item in committed}
    admissions = []
    attempted = evaluated = 0

    def admit(item, attempt, stage):
        if len(committed) == capacity or item is None or item.alignment in seen:
            return False
        committed.append(item)
        seen.add(item.alignment)
        admissions.append((attempt, stage))
        return True

    context = nullcontext() if workers == 1 else ProcessPoolExecutor(
        max_workers=workers, initializer=initialize, initargs=(library, settings, pool, generation, sparse))
    with context as executor:
        for start in range(1, budget + 1, batch):
            if len(committed) == capacity:
                break
            indices = range(start, min(start + batch, budget + 1))
            if executor is None:
                trials = [make_trial(library, settings, pool, generation, index, sparse) for index in indices]
            else:
                trials = list(executor.map(evaluate, indices))
            evaluated += len(trials)
            for attempt, trial in zip(indices, trials):
                attempted = attempt
                if admit(trial.crossover, attempt, "crossover"):
                    admit(trial.shuffle, attempt, "shuffle")
                admit(trial.segment, attempt, "segment")
                if len(committed) == capacity:
                    break
    return Generation(tuple(committed), tuple(admissions), attempted, evaluated, len(committed) == capacity)


def synthetic(seed, n, length, population_size):
    if n < 2 or length < 2 or population_size < 2:
        raise ValueError("The synthetic case needs at least two rows, positions and alignments")
    rng = Random(seed)
    pairs = [(i, j, Fraction(1 + (i + j) % 7, 7),
              [(r, r) for r in range(1, length + 1) if (i + j + r) % 5])
             for i in range(n) for j in range(i + 1, n)]
    library = Library.build((length,) * n, pairs)
    population = []
    for _ in range(population_size):
        moved = []
        for row in range(n):
            # Each row gains a distinct random set of gaps without changing the input residues.
            occupied = set(rng.sample(range(length + max(1, length // 12)), length))
            cursor = iter(range(1, length + 1))
            moved.append(tuple(next(cursor) if c in occupied else 0 for c in range(length + max(1, length // 12))))
        alignment = columns(moved)
        population.append(Individual(alignment, library.score(alignment)))
    return library, tuple(population)


def read_problem(path):
    data = json.loads(path.read_text(), parse_float=Fraction)
    library = Library.build(tuple(data["lengths"]), data["library"])
    population = []
    for alignment_rows in data["population"]:
        if len(alignment_rows) != len(library.lengths) or len({len(r) for r in alignment_rows}) != 1:
            raise ValueError("Population rows must match the input lengths and form a rectangular alignment")
        if any(type(p) is not int for row in alignment_rows for p in row):
            raise ValueError("Aligned positions must be integers")
        alignment = columns(alignment_rows)
        validate(alignment, library)
        if len(alignment) > 2 * max(library.lengths):
            raise ValueError("Starting parents must respect the alignment width cap")
        population.append(Individual(alignment, library.score(alignment)))
    if not population or len({c.alignment for c in population}) != len(population):
        raise ValueError("Provide a nonempty, duplicate-free initial population")
    return library, tuple(population)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path)
    parser.add_argument("--seed", type=int, default=19)
    parser.add_argument("--rows", type=int, default=12)
    parser.add_argument("--length", type=int, default=80)
    parser.add_argument("--population", type=int, default=32)
    parser.add_argument("--generations", type=int, default=1)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--batch", type=int, default=1)
    parser.add_argument("--budget", type=int, default=1000)
    parser.add_argument("--dense", action="store_true")
    args = parser.parse_args()
    try:
        if args.generations < 1:
            raise ValueError("Use at least one generation")
        library, pool = (read_problem(args.input) if args.input else
                         synthetic(args.seed, args.rows, args.length, args.population))
        output = []
        for generation in range(args.generations):
            result = next_generation(library, Settings(args.seed), pool, generation,
                                     args.workers, args.batch, args.budget, not args.dense)
            pool = result.population
            output.append({"attempted": result.attempted, "evaluated": result.evaluated,
                           "complete": result.complete, "admissions": result.admissions})
            if not result.complete:
                break
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as error:
        parser.error(str(error))
    champions = [{"score": str(fitness(c.score)), "rows": rows(c.alignment)} for c in pool]
    print(json.dumps({"generations": output, "population": champions}, indent=2))


if __name__ == "__main__":
    main()
