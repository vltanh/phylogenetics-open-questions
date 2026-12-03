"""Exact arithmetic for synthetic core-register models."""
from fractions import Fraction
from itertools import combinations, product


def lengths(rows, core, registers):
    return tuple(core + row * (registers - 1) for row in range(rows))


def reference_pairs(rows, core, shift):
    return {
        (i, j): {(a + i * shift, a + j * shift) for a in range(core)}
        for i, j in combinations(range(rows), 2)
    }


def emit_distribution(observed, alphabet, retain):
    """Probability of one shared latent column under the refresh channel."""
    reset = (1 - retain) / alphabet
    return sum(
        product_fraction(reset + retain * (letter == ancestor) for letter in observed)
        for ancestor in range(alphabet)
    ) / alphabet


def product_fraction(values):
    result = Fraction(1)
    for value in values:
        result *= value
    return result


def likelihood(strings, core, shift, alphabet, retain):
    """Probability of all leaves under the stated fixed shift."""
    rows = len(strings)
    flank = sum(map(len, strings)) - rows * core
    core_prob = product_fraction(
        emit_distribution([row[i + r * shift] for r, row in enumerate(strings)], alphabet, retain)
        for i in range(core)
    )
    return Fraction(1, alphabet ** flank) * core_prob


def conditional_weights(strings, core, registers, alphabet, retain):
    factors = tuple(likelihood(strings, core, j, alphabet, retain) for j in range(registers))
    normalizer = sum(factors)
    if normalizer == 0:
        raise ValueError("This observation has probability zero under every register")
    return tuple(factor / normalizer for factor in factors)


def best_posterior_recall(strings, core, posterior):
    """Exact mask-lattice optimum, with posterior reference membership as a weight."""
    row_lengths = tuple(map(len, strings))
    rows = len(strings)
    pairs = tuple(combinations(range(rows), 2))
    membership = {pair: {} for pair in pairs}
    for shift, p in enumerate(posterior):
        references = reference_pairs(rows, core, shift)
        for pair in pairs:
            membership[pair].update((position, p) for position in references[pair])
    initial = (0,) * rows
    states = [range(n + 1) for n in row_lengths]
    best = {initial: Fraction(0)}
    for x in product(*states):
        available = tuple(r for r in range(rows) if x[r] < row_lengths[r])
        for count in range(1, len(available) + 1):
            for advanced in combinations(available, count):
                y = tuple(p + (r in advanced) for r, p in enumerate(x))
                contribution = sum(
                    membership[i, j].get((x[i], x[j]), 0) for i, j in combinations(advanced, 2)
                )
                best[y] = max(best.get(y, Fraction(0)), best[x] + contribution)
    return best[row_lengths] / (len(pairs) * core)


def capacity_ratio(rows, core, registers):
    sizes = lengths(rows, core, registers)
    pair_caps = sum(min(a, b) for a, b in combinations(sizes, 2))
    return Fraction(pair_caps, core * (rows * (rows - 1) // 2))


def moment(alphabet, rows, retain):
    rho = retain ** 2
    return ((1 + (alphabet - 1) * rho) ** rows +
            (alphabet - 1) * (1 - rho) ** rows) / alphabet


def true_pair_identity_probability(alphabet, retain):
    return (1 + (alphabet - 1) * retain ** 2) / alphabet


def binomial_upper_tail(trials, probability, first_count):
    """Exact probability of at least first_count successes."""
    from math import comb
    return sum(comb(trials, x) * probability ** x * (1 - probability) ** (trials - x)
               for x in range(first_count, trials + 1))
