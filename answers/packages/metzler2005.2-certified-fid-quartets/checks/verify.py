"""Exact small checks for the FID likelihood and redraw certificates."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial

ZERO = (0, 0, 0, 0)
FULL = (1, 1, 1, 1)
MASKS = (ZERO, FULL, (1, 0, 0, 0), (0, 1, 0, 0),
         (0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1))


def kernel(seed):
    """Two-state marked machines with a positive full-mask marker."""
    rows = []
    for state in range(2):
        coefficients = [1 + ((k + 3 * seed + 2 * state) % 7)
                        for k in range(len(MASKS))]
        total = sum(coefficients)
        rows.append([
            (mask, (state + k + seed) % 2, Q(n, total), (state + k) % 2, k)
            for k, (mask, n) in enumerate(zip(MASKS, coefficients))
        ])
    return rows


def emission(event, position, words):
    mask, _, _, favoured, _ = event
    if words is None:
        return Q(1)
    weight = Q(1)
    for j, consumed in enumerate(mask):
        if consumed:
            weight *= Q(3 if words[j][position[j] - 1] == favoured else 1, 4)
    return weight


def dot(left, right):
    return sum((a * b for a, b in zip(left, right)), Q(0))


def silent_closure(rows):
    def entry(i, j):
        silent = sum(event[2] for event in rows[i]
                     if event[0] == ZERO and event[1] == j)
        return Q(i == j) - silent

    a, b = entry(0, 0), entry(0, 1)
    c, d = entry(1, 0), entry(1, 1)
    determinant = a * d - b * c
    assert determinant > 0
    return ((d / determinant, -b / determinant),
            (-c / determinant, a / determinant))


def grid(target):
    return set(product(*(range(n + 1) for n in target)))


def increment(position, mask):
    return tuple(k + d for k, d in zip(position, mask))


def forward(rows, target, band, words):
    """Calculate retained weight and first-exit flux on a prefix grid."""
    prefix = {position: [Q(0), Q(0)] for position in band}
    prefix[ZERO][0] = Q(1)
    closure = silent_closure(rows)
    columns = tuple(zip(*closure))
    terminal = [events[1][2] for events in rows]
    score = flux = Q(0)
    for k in sorted(band, key=sum):
        closed = [dot(prefix[k], column) for column in columns]
        if k == target:
            score = dot(closed, terminal)
            continue
        for i, events in enumerate(rows):
            for event in events:
                mask, j, transition, _, _ = event
                if mask == ZERO:
                    continue
                end = increment(k, mask)
                if any(x > y for x, y in zip(end, target)):
                    continue
                mass = closed[i] * transition * emission(event, end, words)
                if end in band:
                    prefix[end][j] += mass
                else:
                    flux += mass
    return score, flux


def backwards(rows, target, words):
    """Direct equations from the next transition, evaluated in reverse."""
    closure = silent_closure(rows)

    @cache
    def suffix(k):
        values = [Q(0), Q(0)]
        for i, events in enumerate(rows):
            for event in events:
                mask, j, transition, _, marker = event
                if k == target:
                    if marker == 1:
                        values[i] += transition
                    continue
                if mask == ZERO:
                    continue
                end = increment(k, mask)
                if any(x > y for x, y in zip(end, target)):
                    continue
                values[i] += transition * emission(event, end, words) * suffix(end)[j]
        return tuple(dot(row, values) for row in closure)

    return suffix(ZERO)[0]


def verify_bands():
    count = 0
    for seed, target in product(range(9), ((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 1, 2))):
        rows = kernel(seed)
        points = grid(target)
        words = tuple(tuple((i + j + seed) % 2 for i in range(n))
                      for j, n in enumerate(target))
        full_words = backwards(rows, target, words)
        full_lengths = backwards(rows, target, None)
        assert 0 <= full_words <= full_lengths <= 1
        for divisor in (*range(2, 10), 1):
            band = {k for k in points if
                    (sum((i + 1) * x for i, x in enumerate(k)) + seed) % divisor == 0}
            band.update((ZERO, target))
            score, exit_weight = forward(rows, target, band, words)
            length_score, length_exit = forward(rows, target, band, None)
            assert 0 <= full_words - score <= exit_weight
            assert 0 <= full_words - score <= full_lengths - length_score <= length_exit
            if length_score:
                limit = length_score + length_exit
                assert score / limit <= full_words / full_lengths <= (score + length_exit) / limit
            if band == points:
                assert (score, length_score) == (full_words, full_lengths)
                assert exit_weight == length_exit == 0
            count += 1
    return count


def interval_profile(intervals):
    return max(lower for lower, _ in intervals), max(upper for _, upper in intervals)


def compatible_patterns(profile):
    best_lower = max(lower for lower, _ in profile)
    return [i for i, (_, upper) in enumerate(profile) if best_lower <= upper]


def distances(edges, start):
    seen = {start: 0}
    queue = [start]
    for u in queue:
        for x, y in edges:
            v = y if x == u else x if y == u else None
            if v is not None and v not in seen:
                seen[v] = 1 + seen[u]
                queue.append(v)
    return seen


def quartet_after_insert(edges, split_edge, q):
    u, v = split_edge
    attached = [e for e in edges if e != split_edge] + [(u, 8), (8, v), (8, 9)]
    paths = {a: distances(attached, a) for a in (*q, 9)}
    sums = [paths[9][a] + paths[b][c]
            for a, b, c in ((q[0], q[1], q[2]), (q[1], q[0], q[2]), (q[2], q[0], q[1]))]
    assert sums.count(min(sums)) == 1
    return sums.index(min(sums))


def verify_assembly():
    edges = [(0, 5), (1, 5), (5, 6), (2, 6), (6, 7), (3, 7), (4, 7)]
    triples = list(combinations(range(5), 3))
    attachment = [[quartet_after_insert(edges, edge, q) for q in triples] for edge in edges]
    certified = histories = 0
    for true_edge, unknown in product(range(len(edges)), combinations(range(len(triples)), 2)):
        choices = []
        for j, true_topology in enumerate(attachment[true_edge]):
            fit_grid = [
                [(Q(0), Q(1)), (Q(1, 4), Q(1))] if j in unknown
                else [(Q(t == true_topology), Q(t == true_topology)), (Q(0), Q(0))]
                for t in range(3)
            ]
            choices.append(compatible_patterns(list(map(interval_profile, fit_grid))))
        lower = [sum(topology not in allowed for topology, allowed in zip(pattern, choices))
                 for pattern in attachment]
        upper = [sum(allowed != [topology] for topology, allowed in zip(pattern, choices))
                 for pattern in attachment]
        winner = [a for a in range(len(edges))
                  if all(upper[a] < lower[b] for b in range(len(edges)) if b != a)]
        certified += bool(winner)
        for result in product(*choices):
            scores = [sum(x != y for x, y in zip(result, pattern)) for pattern in attachment]
            assert all(l <= v <= u for l, v, u in zip(lower, scores, upper))
            if winner:
                assert [a for a, score in enumerate(scores) if score == min(scores)] == winner
            histories += 1
    assert certified > 0
    return histories, certified


def empty_probability(n, rho, elapsed):
    immigrants_empty = 1 / (1 + elapsed)
    one_family_empty = 1 - immigrants_empty
    if n == 0:
        return immigrants_empty
    return immigrants_empty * one_family_empty * (rho + (1 - rho) * one_family_empty)**(n - 1)


def exp_minus_interval(x):
    assert 0 <= x <= 1
    terms = [(-x)**j / factorial(j) for j in range(20)]
    return sum(terms), sum(terms[:-1])


def verify_redraw():
    count = 0
    sample_times = (Q(1, 10), Q(1, 4), Q(1, 2))
    for rho, s, t, n in product((Q(1, 5), Q(1, 2), Q(4, 5)),
                                 sample_times, sample_times, range(6)):
        not_empty = 1 - empty_probability(n, rho, t)
        _, start_survival_upper = exp_minus_interval(t)
        _, final_survival_upper = exp_minus_interval(s)
        lower_defect = (rho / (1 - rho) * (1 - final_survival_upper)
                        * (not_empty - start_survival_upper * bool(n)))
        assert lower_defect > 0
        if n:
            # Independently average over all Bernoulli boundary configurations.
            family_empty = t / (1 + t)
            expected_all_extinct = sum(
                (1 - rho)**sum(cuts) * rho**(n - 1 - sum(cuts))
                * family_empty**(1 + sum(cuts))
                for cuts in product((0, 1), repeat=n - 1))
            assert expected_all_extinct / (1 + t) == 1 - not_empty
        count += 1
    return count


if __name__ == "__main__":
    bands = verify_bands()
    assignments, certified = verify_assembly()
    redraw = verify_redraw()
    print(f"Verified {bands} marked-chain band checks, {assignments} insertion vote tables "
          f"with {certified} certified insertions, and {redraw} exact FID redraw enclosures.")
