"""Exact, standard-library reference implementation of the Gibbs row update."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache, cached_property
from math import lcm, prod
from random import Random


@dataclass(frozen=True)
class Substitution:
    alphabet: str
    joint: tuple[tuple[Fraction, ...], ...]

    def __post_init__(self):
        width = len(self.alphabet)
        if (
            not width
            or len(set(self.alphabet)) != width
            or len(self.joint) != width
            or any(len(row) != width for row in self.joint)
            or any(mass <= 0 for row in self.joint for mass in row)
            or sum(map(sum, self.joint)) != 1
            or any(
                self.joint[i][j] != self.joint[j][i]
                for i in range(width)
                for j in range(width)
            )
        ):
            raise ValueError("expected a positive symmetric normalized joint matrix")

    @cached_property
    def marginals(self):
        return tuple(sum(row) for row in self.joint)

    def emission(self, column):
        """The column is keyed by its ordered letters, with gaps removed."""
        indices = tuple(self.alphabet.index(letter) for letter in column)
        marginals = self.marginals
        return sum(
            marginals[parent]
            * prod(
                self.joint[parent][child] / marginals[parent]
                for j, child in enumerate(indices)
                if i != j
            )
            for i, parent in enumerate(indices)
        ) / len(indices)


def block_start(previous, current):
    return current.bit_count() >= 2 and current != previous


def block_count(alignment):
    return sum(
        block_start(previous, current)
        for previous, current in zip((0,) + alignment, alignment)
    )


def projection(alignment, row):
    remove = ~(1 << row)
    return tuple(mask & remove for mask in alignment if mask & remove)


def letters_at(column_mask, observed, positions):
    return tuple(
        observed[row][positions[row]]
        for row in range(len(observed))
        if column_mask & (1 << row)
    )


def likelihood(matrix, observed, alignment):
    positions = [0] * len(observed)
    mass = Fraction(1)
    for mask in alignment:
        mass *= matrix.emission(letters_at(mask, observed, positions))
        for row in range(len(observed)):
            if mask & (1 << row):
                positions[row] += 1
    return mass


def support_step(previous, current, pair):
    # Original pair orientation is in the global row labels.
    return not (pair and previous == 2 and current == 1)


def weighted_choice(weighted, rng):
    options = [(value, Fraction(weight)) for value, weight in weighted if weight > 0]
    if not options:
        raise ValueError("empty conditional support")
    denominator = lcm(*(weight.denominator for _, weight in options))
    masses = [
        weight.numerator * (denominator // weight.denominator)
        for _, weight in options
    ]
    draw = rng.randrange(sum(masses))
    for (value, _), mass in zip(options, masses):
        if draw < mass:
            return value
        draw -= mass
    raise RuntimeError("unreachable cumulative-weight endpoint")


class RowTable:
    """Forward sums and incoming edges for one exact row conditional."""

    def __init__(self, observed, row, profile, matrix, count_weights):
        self.origin = (0, 0, 0, 0)
        self.sums = {self.origin: Fraction(1)}
        self.incoming = defaultdict(list)
        self.count_weights = count_weights
        row_mask = 1 << row
        sequence = observed[row]
        pair = len(observed) == 2
        profile_letters = []
        positions = [0] * len(observed)
        for mask in profile:
            profile_letters.append(letters_at(mask, observed, positions))
            for other in range(len(observed)):
                if mask & (1 << other):
                    positions[other] += 1
        emission_for = (lambda column: Fraction(1)) if matrix is None else cache(matrix.emission)
        cap = max(count for count, weight in count_weights.items() if weight > 0)
        layers = [dict() for _ in range(len(sequence) + len(profile) + 1)]
        layers[0][self.origin] = None
        for layer in layers:
            for state in layer:
                i, j, last_move, count = state
                previous = (0, row_mask, profile[j - 1] if j else 0,
                            (profile[j - 1] | row_mask) if j else 0)[last_move]
                moves = []
                if i < len(sequence):
                    moves.append((i + 1, j, 1, row_mask, (sequence[i],)))
                if j < len(profile):
                    letters = profile_letters[j]
                    moves.append((i, j + 1, 2, profile[j], letters))
                    if i < len(sequence):
                        moves.append((i + 1, j + 1, 3, profile[j] | row_mask,
                                      letters + (sequence[i],)))
                for next_i, next_j, move, current, column in moves:
                    next_count = count + block_start(previous, current)
                    if next_count > cap or not support_step(previous, current, pair):
                        continue
                    target = (next_i, next_j, move, next_count)
                    emission = emission_for(column)
                    self.sums[target] = self.sums.get(target, 0) + self.sums[state] * emission
                    self.incoming[target].append((state, current, emission))
                    layers[next_i + next_j][target] = None
        self.finals = tuple(
            state for state in layers[-1]
            if count_weights.get(state[3], 0) > 0
        )
        self.partition = sum(
            self.sums[state] * self.count_weights[state[3]] for state in self.finals
        )

    def sample(self, rng):
        state = weighted_choice(
            ((state, self.sums[state] * self.count_weights[state[3]])
             for state in self.finals),
            rng,
        )
        reverse = []
        while state != self.origin:
            state, mask = weighted_choice(
                (((previous, mask), self.sums[previous] * emission)
                 for previous, mask, emission in self.incoming[state]),
                rng,
            )
            reverse.append(mask)
        return tuple(reversed(reverse))


def pair_count_weights(lengths, count_prior):
    """Return p_k/N_k for feasible source block counts."""
    if len(lengths) != 2 or any(n < 0 for n in lengths):
        raise ValueError("expected two nonnegative row lengths")
    if not count_prior or not any(weight > 0 for weight in count_prior.values()):
        raise ValueError("expected positive mass on at least one count")
    if any(count < 0 or weight < 0 for count, weight in count_prior.items()):
        raise ValueError("block counts and their masses must be nonnegative")
    observed = tuple("?" * length for length in lengths)
    all_counts = dict.fromkeys(range(sum(lengths) + 1), 1)
    table = RowTable(observed, 0, (2,) * lengths[1], None, all_counts)
    counts = Counter()
    for state in table.finals:
        counts[state[3]] += table.sums[state]
    weights = {}
    for count, prior in count_prior.items():
        if prior > 0:
            if not counts[count]:
                raise ValueError(f"positive prior on infeasible block count {count}")
            weights[count] = Fraction(prior) / counts[count]
    return weights


def random_scan_step(observed, alignment, index, matrices, prior, count_weights, rng):
    """Use equal positive scan probabilities for rows and the matrix index."""
    row = rng.randrange(len(observed) + 1)
    if row < len(observed):
        profile = projection(alignment, row)
        updated = RowTable(observed, row, profile, matrices[index], count_weights).sample(rng)
        return updated, index
    selector = (
        (candidate, mass * likelihood(matrices[candidate], observed, alignment))
        for candidate, mass in enumerate(prior)
    )
    return alignment, weighted_choice(selector, rng)


def demonstration():
    observed = ("01", "00", "1")
    matrices = (
        Substitution("01", ((Fraction(1, 3), Fraction(1, 6)),
                           (Fraction(1, 6), Fraction(1, 3)))),
        Substitution("01", ((Fraction(1, 2), Fraction(1, 8)),
                           (Fraction(1, 8), Fraction(1, 4)))),
    )
    priors = (Fraction(1, 2), Fraction(1, 2))
    alignment = tuple(
        1 << row for row, sequence in enumerate(observed) for _ in sequence
    )
    index = 0
    count_weights = {k: Fraction(1, k + 1) for k in range(6)}
    rng = Random(1998)
    samples = Counter()
    for iteration in range(1100):
        alignment, index = random_scan_step(
            observed, alignment, index, matrices, priors, count_weights, rng
        )
        if iteration >= 100:
            samples[index, block_count(alignment)] += 1
    for (matrix, blocks), frequency in sorted(samples.items()):
        print(f"matrix={matrix}, blocks={blocks}, proportion={frequency / 1000:.3f}")


if __name__ == "__main__":
    demonstration()
