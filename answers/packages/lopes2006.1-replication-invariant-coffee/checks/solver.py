"""Normalized library consistency on the Lopes–Moritz bitmask chromosome."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm


def advanced(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def canonical(a, b):
    return (a, b) if a < b else (b, a)


def paths_at(lengths, state):
    allowed = sum(1 << i for i, x in enumerate(state) if x < lengths[i])
    mask = allowed
    while mask:
        yield mask
        mask = (mask - 1) & allowed


def step(state, mask):
    return tuple(x + int(bool(mask & (1 << i))) for i, x in enumerate(state))


def counts(lengths, library, path):
    """Pair hits and projected lengths, with double-gap columns discarded."""
    state = [0] * len(lengths)
    matching = Counter()
    matching_library = Counter()
    for mask in path:
        if not 0 < mask < 1 << len(lengths):
            raise ValueError("Every chromosome mask must advance at least one valid row")
        rows = list(advanced(mask))
        if any(state[i] >= lengths[i] for i in rows):
            raise ValueError("Chromosome consumes beyond the end of a row")
        for i, j in combinations(rows, 2):
            matching[i, j] += 1
            if (state[i], state[j]) in library.get((i, j), ()):
                matching_library[i, j] += 1
        for i in rows:
            state[i] += 1
    if tuple(state) != tuple(lengths):
        raise ValueError("Chromosome leaves unconsumed residues")
    return {(i, j): (matching_library[i, j], lengths[i] + lengths[j] - matching[i, j])
            for i, j in combinations(range(len(lengths)), 2)}


def value(weights, pair_counts):
    numerator = sum(w * pair_counts[p][0] for p, w in weights.items())
    denominator = sum(w * pair_counts[p][1] for p, w in weights.items())
    if denominator <= 0:
        raise ValueError("A positive total projected length is required")
    return Fraction(numerator, denominator)


def expand_problem(lengths, library, weights, classes):
    """Lift a class problem to repeated copies in a given row order."""
    multiplicities = Counter(classes)
    if set(multiplicities) != set(range(len(lengths))):
        raise ValueError("Each class must have at least one row")
    new_weights = {}
    new_library = {}
    for i, j in combinations(range(len(classes)), 2):
        a, b = classes[i], classes[j]
        if a == b:
            continue
        key = canonical(a, b)
        w = weights.get(key, 0)
        new_weights[i, j] = Fraction(w, multiplicities[a] * multiplicities[b])
        hits = library.get(key, ())
        new_library[i, j] = hits if a < b else {(y, x) for x, y in hits}
    return tuple(lengths[c] for c in classes), new_library, new_weights


def restrict_path(path, selections):
    bits_by_row = {row: 1 << i for i, row in enumerate(selections)}
    out = []
    for mask in path:
        projection = sum(bits_by_row.get(row, 0) for row in advanced(mask))
        if projection:
            out.append(projection)
    return out


def require_coadvance(lengths, path):
    """Enforce the printed length cap without reducing a nonnegative score."""
    if any(mask.bit_count() > 1 for mask in path):
        return path
    rows = [i for i, length in enumerate(lengths) if length > 0]
    if len(rows) < 2:
        raise ValueError("The printed length cap requires at least two nonempty rows")
    shared = set(rows[:2])
    first = sum(1 << i for i in shared)
    return [first] + [1 << i for i in rows for _ in range(lengths[i] - (i in shared))]


def replicate_path(path, classes):
    return [sum(1 << i for i, c in enumerate(classes) if mask & (1 << c)) for mask in path]


def round_representatives(classes, weights, pair_counts):
    """Select one copy per class by maximizing conditional expected slack."""
    groups = [[i for i, c in enumerate(classes) if c == a] for a in range(len(set(classes)))]
    expanded_weights = {}
    for i, j in pair_counts:
        a, b = classes[i], classes[j]
        if a != b:
            expanded_weights[i, j] = Fraction(weights.get(canonical(a, b), 0),
                                              len(groups[a]) * len(groups[b]))
    ratio = value(expanded_weights, pair_counts)

    def slack(a, i, b, j):
        hits, length = pair_counts[canonical(i, j)]
        return weights.get(canonical(a, b), 0) * (hits - ratio * length)

    selected = []
    for a, group in enumerate(groups):
        def expectation(i):
            chosen = sum(slack(b, j, a, i) for b, j in enumerate(selected))
            future = sum(
                Fraction(sum(slack(a, i, b, j) for j in other), len(other))
                for b, other in enumerate(groups) if b > a
            )
            return chosen + future

        selected.append(max(group, key=expectation))
    return selected


def best_for_threshold(lengths, library, integer_weights, threshold):
    """Exact longest path for numerator minus threshold times denominator."""
    initial = (0,) * len(lengths)
    states = [range(n + 1) for n in lengths]
    best = {initial: 0}
    predecessor = {}
    a, b = threshold.numerator, threshold.denominator
    for x in product(*states):
        if x not in best:
            continue
        for mask in paths_at(lengths, x):
            y = step(x, mask)
            delta = 0
            for (i, j), w in integer_weights.items():
                both = mask & (1 << i) and mask & (1 << j)
                if mask & ((1 << i) | (1 << j)):
                    hit = both and (x[i], x[j]) in library.get((i, j), ())
                    delta += w * (b * int(bool(hit)) - a)
            candidate = best[x] + delta
            if y not in best or candidate > best[y]:
                best[y] = candidate
                predecessor[y] = x, mask
    final = tuple(lengths)
    path = []
    x = final
    while x != initial:
        x, mask = predecessor[x]
        path.append(mask)
    return best[final], list(reversed(path))


def exact_best(lengths, library, weights, *, source_bound=False):
    """Use bounded integer denominators and a rational lattice decision query."""
    scale = lcm(*(Fraction(w).denominator for w in weights.values()))
    integer_weights = {p: int(w * scale) for p, w in weights.items() if w}
    if any(w < 0 for w in integer_weights.values()):
        raise ValueError("Pair weights must be nonnegative")
    bound = sum(w * (lengths[i] + lengths[j]) for (i, j), w in integer_weights.items())
    if bound == 0:
        raise ValueError("A positive denominator bound is required")
    zero, one = Fraction(0), Fraction(1)
    _, before = best_for_threshold(lengths, library, integer_weights, zero)
    best = value(integer_weights, counts(lengths, library, before))
    lower, upper = best, one
    for _ in range(2 * bound.bit_length() + 1):
        if lower == upper:
            break
        trial = (lower + upper) / 2
        slack, candidate = best_for_threshold(lengths, library, integer_weights, trial)
        if slack >= 0:
            ratio = value(integer_weights, counts(lengths, library, candidate))
            if ratio > best:
                best, before = ratio, candidate
            lower = ratio
        else:
            upper = trial
    if source_bound:
        before = require_coadvance(lengths, before)
    return best, before


def error_bound(lengths, library1, library2, weights):
    """Uniform score change bound when the weights stay fixed."""
    numerator = 0
    denominator = 0
    for (i, j), w in weights.items():
        first = set(library1.get((i, j), ()))
        second = set(library2.get((i, j), ()))
        numerator += w * max(len(first - second), len(second - first))
        denominator += w * max(lengths[i], lengths[j])
    if denominator <= 0:
        raise ValueError("A positive total projected length is required")
    return min(Fraction(1), Fraction(numerator, denominator))
