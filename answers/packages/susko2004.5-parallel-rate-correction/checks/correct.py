"""Fourier diagnosis of paired terminal rate dependence under JC69."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import log, prod

LEAVES = frozenset(range(4))
SPLITS = (frozenset((0, 1)), frozenset((0, 2)), frozenset((0, 3)))


def sign(char, state):
    return -1 if (char & state).bit_count() % 2 else 1


def pattern_moments(distribution):
    """Return all pair, triple and split coefficients used by the correction."""
    coefficients = {}
    for size in (2, 3):
        for subset in combinations(sorted(LEAVES), size):
            chars = (1, 1) if size == 2 else (1, 2, 3)
            coefficients[frozenset(subset)] = sum(
                p * prod(sign(char, state[i]) for char, i in zip(chars, subset))
                for state, p in distribution.items()
            )
    quads = {
        split: sum(p * prod(sign(1 if i in split else 2, state[i]) for i in LEAVES)
                   for state, p in distribution.items())
        for split in SPLITS
    }
    return coefficients, quads


def correct(pairs_and_triples, quads):
    """Infer quartet, central mean fidelity, terminal means and corrected pair fidelities.

    This exact evaluation accepts population moments. Empirical inputs near
    a split tie or a vanishing coefficient should use confidence intervals.
    """
    split = max(SPLITS, key=quads.__getitem__)
    rivals = [quads[key] for key in SPLITS if key != split]
    full = quads[split]
    if full <= max(rivals) or min(rivals) <= 0:
        raise ValueError("a positive, resolved quartet is required")
    central = sum(rivals)/(2*full)
    adjusted = {}
    for subset, value in pairs_and_triples.items():
        cross = bool(subset & split and subset - split)
        adjusted[subset] = value/central if cross else value
    ratios, corrected = {}, {}
    means = {i: full/adjusted[LEAVES-{i}] for i in LEAVES}
    for i, j in combinations(sorted(LEAVES), 2):
        pair = frozenset((i, j))
        ratio = (full * adjusted[LEAVES-pair] /
                 (adjusted[LEAVES-{i}] * adjusted[LEAVES-{j}]))
        ratios[pair] = ratio
        corrected[pair] = pairs_and_triples[pair]/ratio
        means[i] /= ratio
        means[j] /= ratio
    return split, central, means, ratios, corrected


def species_distances(rows):
    """Run the correction on aligned JC states encoded as integers 0 through 3."""
    n = len(rows)
    if n < 4 or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("supply at least four nonempty, equally long rows")
    distances, ratios = {}, {}
    for i, j in combinations(range(n), 2):
        auxiliary = [k for k in range(n) if k not in (i, j)][:2]
        local_rows = [rows[k] for k in (i, j, *auxiliary)]
        counts = Counter(zip(*local_rows))
        law = {state: F(total, len(rows[0])) for state, total in counts.items()}
        _, _, _, corrections, pair_fidelities = correct(*pattern_moments(law))
        pair = frozenset((0, 1))
        distances[i, j] = -0.75*log(pair_fidelities[pair])
        ratios[i, j] = corrections[pair]
    return distances, ratios
