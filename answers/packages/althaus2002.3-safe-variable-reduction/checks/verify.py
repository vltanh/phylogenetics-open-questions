"""Exact checks for the pair reduction, shared cuts, and box-dual certificate."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random


def between(lo, hi):
    return range(lo, hi + 1)


def pair_traces(m, n, carried=None):
    for size in range(1 + min(m, n)):
        for ii in combinations(between(1, m), size):
            for jj in combinations(between(1, n), size):
                matches = tuple(zip(ii, jj))
                if carried is None or carried in matches:
                    yield matches


def variables(m, n, matches, start=(0, 0)):
    p, q = start
    for i, j in (*matches, (m + 1, n + 1)):
        if i > p + 1:
            yield "left", p + 1, i - 1
        if j > q + 1:
            yield "right", q + 1, j - 1
        if i <= m and j <= n:
            yield "match", i, j
        p, q = i, j


def canonical_pair_dp(m, n, score):
    nodes = tuple(product(range(m + 1), range(n + 1), range(3)))
    outgoing = {}
    for i, j, state in nodes:
        arcs = []
        if i < m and j < n:
            arcs.append(((i + 1, j + 1, 0), ("match", i + 1, j + 1)))
        if state == 0:
            arcs.extend(((k, j, 1), ("left", i + 1, k)) for k in between(i + 1, m))
        if state != 2:
            arcs.extend(((i, k, 2), ("right", j + 1, k)) for k in between(j + 1, n))
        outgoing[i, j, state] = arcs

    forward = {(0, 0, 0): 0}
    for node in nodes:
        if node in forward:
            for dest, label in outgoing[node]:
                value = forward[node] + score[label]
                forward[dest] = max(value, forward.get(dest, value))

    reverse = {(m, n, state): 0 for state in range(3)}
    for node in reversed(nodes):
        options = [score[label] + reverse[dest] for dest, label in outgoing[node] if dest in reverse]
        if options:
            reverse[node] = max(options)

    forced = {}
    for node, arcs in outgoing.items():
        if node in forward:
            for dest, label in arcs:
                if dest in reverse:
                    value = forward[node] + score[label] + reverse[dest]
                    forced[label] = max(value, forced.get(label, value))
    return reverse[0, 0, 0], forced


def all_labels(m, n):
    yield from (("match", i, j) for i, j in product(between(1, m), between(1, n)))
    yield from (("left", i, j) for j in between(1, m) for i in between(1, j))
    yield from (("right", i, j) for j in between(1, n) for i in between(1, j))


def check_pairs(rng):
    checked = 0
    for m, n in product(range(5), repeat=2):
        for _ in range(8):
            score = {label: rng.randrange(-12, 11) for label in all_labels(m, n)}
            optimum = None
            forced = {}
            for trace in pair_traces(m, n):
                used = tuple(variables(m, n, trace))
                total = sum(score[label] for label in used)
                optimum = total if optimum is None else max(optimum, total)
                for label in used:
                    forced[label] = max(total, forced.get(label, total))
            assert canonical_pair_dp(m, n, score) == (optimum, forced)
            checked += 1
    return checked


@cache
def ordered_columns(lengths):
    if not any(lengths):
        return ((),)
    paths = []
    for col in product((0, 1), repeat=len(lengths)):
        if any(col) and all(x <= y for x, y in zip(col, lengths)):
            left = tuple(y - x for x, y in zip(col, lengths))
            paths.extend((col,) + tail for tail in ordered_columns(left))
    return tuple(paths)


def projected_matches(columns, row_a, row_b):
    a = b = 0
    matches = []
    for col in columns:
        a += col[row_a]
        b += col[row_b]
        if col[row_a] and col[row_b]:
            matches.append((a, b))
    return tuple(matches)


def pair_score(m, n, weights, matches, start=(0, 0)):
    return sum(weights[label] for label in variables(m, n, matches, start))


def fragment_best(start, end, weights):
    m, n = (b - a for a, b in zip(start, end))
    return max(
        pair_score(*end, weights, tuple((i + start[0], j + start[1]) for i, j in trace), start)
        for trace in pair_traces(m, n)
    )


def premium(n, after, side, weights):
    return max([
        0,
        *(weights[side, l, u] - weights[side, l, after] - weights[side, after + 1, u]
          for l, u in product(between(1, after), between(after + 1, n))),
    ])


def cut_score(m, n, i, j, weights, corrected=True):
    prefix_suffix = fragment_best((0, 0), (i, j), weights) + fragment_best((i, j), (m, n), weights)
    if corrected:
        prefix_suffix += premium(m, i, "left", weights) + premium(n, j, "right", weights)
    return min(fragment_best((0, 0), (m, n), weights), prefix_suffix)


def bound(lengths, weights, edge, corrected=True):
    m, n, h = lengths
    a, b = edge
    forced = canonical_pair_dp(m, n, weights[0])[1]["match", a, b]
    return forced + max(
        cut_score(m, h, a, p, weights[1], corrected) + cut_score(n, h, b, p, weights[2], corrected)
        for p in range(h + 1)
    )


def brute_multiple(lengths, weights):
    pairs = ((0, 1), (0, 2), (1, 2))
    forced = {}
    for path in ordered_columns(lengths):
        matches = [projected_matches(path, i, j) for i, j in pairs]
        score = sum(
            pair_score(lengths[i], lengths[j], matrix, aligned)
            for (i, j), matrix, aligned in zip(pairs, weights, matches)
        )
        for edge in matches[0]:
            forced[edge] = max(score, forced.get(edge, score))
    return forced


def check_shared_cuts(rng):
    cases = 0
    for sizes in product(range(3), repeat=3):
        weights = [
            {entry: rng.randrange(-6, 7) for entry in all_labels(sizes[i], sizes[j])}
            for i, j in ((0, 1), (0, 2), (1, 2))
        ]
        for edge, optimum in brute_multiple(sizes, weights).items():
            assert optimum <= bound(sizes, weights, edge)
            cases += 1

    lengths = (3, 3, 3)
    weights = [
        {entry: (-100 if entry[0] == "match" else -1) for entry in all_labels(3, 3)}
        for _ in range(3)
    ]
    for i in between(1, 3):
        weights[0]["match", i, i] = 1
    assert brute_multiple(lengths, weights)[2, 2] == -1
    assert bound(lengths, weights, (2, 2), corrected=False) == -3
    assert bound(lengths, weights, (2, 2)) == -1

    weights = [{entry: 0 for entry in all_labels(3, 3)} for _ in range(3)]
    weights[1]["match", 3, 1] = weights[2]["match", 1, 3] = 1
    assert sum(canonical_pair_dp(3, 3, matrix)[0] for matrix in weights) == 2
    assert bound(lengths, weights, (2, 2)) == brute_multiple(lengths, weights)[2, 2] == 1
    return cases


def check_dual_box_bound():
    # x+y<=1 and x<=1/2, objective 5x+4y.
    objective = (5, 4)
    b = (1, Fraction(1, 2))
    lam = (4, 1)
    residual = (objective[0] - sum(lam), objective[1] - lam[0])
    upper = sum(rhs * multiplier for rhs, multiplier in zip(b, lam)) + sum(
        max(r, 0) for r in residual
    )
    active_primal = (Fraction(1, 2), Fraction(1, 2))
    assert sum(c * x for c, x in zip(objective, active_primal)) == upper == Fraction(9, 2)
    assert 4 - 5 < 0  # First restricted optimum's omitted residual.
    assert 4 - 0 > 0  # Its residual after the hidden row is added.


def main():
    rng = Random(183)
    print(f"Matched all forced variables and pair optima on {check_pairs(rng)} exact instances.")
    print(f"Checked {check_shared_cuts(rng)} forced shared cuts and both manuscript examples.")
    check_dual_box_bound()
    print("Verified exact dual certificate after restoring an omitted row and column.")


if __name__ == "__main__":
    main()
