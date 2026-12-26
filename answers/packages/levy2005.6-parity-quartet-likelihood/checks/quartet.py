"""CFN quartet score approximation based on pair distances and parity."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, product
from math import exp, log, prod
from pathlib import Path
import json

PAIRS = tuple(combinations(range(4), 2))
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
NAMES = ("12|34", "13|24", "14|23")
PATTERNS = tuple((1, *s) for s in product((1, -1), repeat=3))
CHARACTERS = tuple(tuple(prod(row[i] for i in subset) for row in PATTERNS)
                   for subset in (*PAIRS, (0, 1, 2, 3)))


def moment_difference(coefficients):
    """Inverse Walsh transform on the seven nonconstant folded characters."""
    return tuple(sum(c*v for c, v in zip(coefficients, row))/8
                 for row in zip(*CHARACTERS))


def frequencies(coefficients):
    return tuple(Fraction(1, 8)+component for component in moment_difference(coefficients))


def moments(probabilities):
    return tuple(sum(q*v for q, v in zip(probabilities, row)) for row in CHARACTERS)


def quartet_moments(pendant, internal=1, split=0):
    return tuple(pendant[i]*pendant[j]*(1 if (i, j) in SPLITS[split] else internal)
                 for i, j in PAIRS) + (prod(pendant),)


def star_projection(pendant):
    """Return the star frequencies, four pendant derivatives, and residual split directions."""
    q = quartet_moments(pendant)
    base = frequencies(q)
    derivatives = [moment_difference([q[k]/pendant[a] if a in edge else 0
                                      for k, edge in enumerate(PAIRS)] + [q[-1]/pendant[a]])
                   for a in range(4)]
    splits = [moment_difference([-q[k] if pair not in split else 0
                                 for k, pair in enumerate(PAIRS)] + [0])
              for split in SPLITS]
    gram = [[inner(u, v, base) for u in derivatives] for v in derivatives]
    residual = []
    for split in splits:
        coefficients = solve(gram, [inner(u, split, base) for u in derivatives])
        residual.append(tuple(v-sum(coef*row[i] for coef, row in zip(coefficients, derivatives))
                              for i, v in enumerate(split)))
    return base, derivatives, residual


def inner(u, v, base):
    return sum(x*y/p for x, y, p in zip(u, v, base))


def solve(matrix, rhs):
    """Gauss-Jordan elimination for a positive definite Gram matrix."""
    rows = [list(row)+[b] for row, b in zip(matrix, rhs)]
    n = len(rows)
    for i in range(n):
        pivot = rows[i][i]
        rows[i] = [value/pivot for value in rows[i]]
        for j in range(n):
            if i != j:
                scale = rows[j][i]
                rows[j] = [x-scale*y for x, y in zip(rows[j], rows[i])]
    return tuple(row[-1] for row in rows)


def fit_star(center_moments):
    """Fit additive star lengths to the six empirical corrected pair distances."""
    pairs = center_moments[:6]
    if any(value <= 0 for value in pairs):
        raise ValueError("the log-distance initializer needs positive pair moments")
    distances = [-log(value) for value in pairs]
    total_lengths = sum(distances)/3
    lengths = [(sum(d for d, pair in zip(distances, PAIRS) if i in pair)-total_lengths)/2
               for i in range(4)]
    if any(length <= 0 for length in lengths):
        raise ValueError("the near-star approximation requires positive fitted pendant lengths")
    return tuple(exp(-value) for value in lengths)


def local_scores(observed_moments):
    """Compute the second-order profile gains using a distance-fitted star."""
    pendant = fit_star(observed_moments)
    base, _, residual = star_projection(pendant)
    observed = frequencies(observed_moments)
    difference = [q-p for q, p in zip(observed, base)]
    return tuple({
        "split": name,
        "gain_per_site": max(0, inner(difference, direction, base))**2
        / (2*inner(direction, direction, base)),
    } for name, direction in zip(NAMES, residual))


def recover_pair_distances(taxa, triple_weights):
    """Invert half the sum of three pairwise path lengths on n >= 5 taxa."""
    n = len(taxa)
    if n < 5 or len(set(taxa)) != n:
        raise ValueError("require at least five distinct taxa")
    expected = {frozenset(triple) for triple in combinations(taxa, 3)}
    if triple_weights.keys() != expected:
        raise ValueError("supply the complete coherent triple table")
    sums = {taxon: 0 for taxon in taxa}
    pairs = {frozenset((a, b)): 0 for a, b in combinations(taxa, 2)}
    for triple, value in triple_weights.items():
        for a, b in combinations(triple, 2):
            pairs[frozenset((a, b))] += 2*value
            sums[a] += 2*value
            sums[b] += 2*value
    total = sum(sums.values())/(3*(n-2))
    row = {a: (sums[a]-total)/(2*(n-3)) for a in taxa}
    return {frozenset(pair): (value-sum(row[a] for a in pair))/(n-4)
            for pair, value in pairs.items()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON array of folded pattern counts")
    args = parser.parse_args()
    counts = json.loads(args.input.read_text())
    if (not isinstance(counts, list) or len(counts) != 8
            or any(type(count) is not int or count < 0 for count in counts)
            or not sum(counts)):
        parser.error("supply eight nonnegative integer counts of positive total")
    try:
        probs = tuple(Fraction(count, sum(counts)) for count in counts)
        results = local_scores(moments(probs))
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps({"folded_patterns": PATTERNS, "profile_approximation": results}, indent=2))
