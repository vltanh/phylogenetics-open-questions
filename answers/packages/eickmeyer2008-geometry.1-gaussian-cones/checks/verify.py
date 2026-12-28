"""Check neighbor-joining history cells over exact rational dissimilarities."""

from fractions import Fraction as F
from itertools import combinations
from random import Random


def pair_order(n):
    return tuple((a, b) for b in range(2, n + 1) for a in range(1, b))


def split(clusters, pair, n):
    side = clusters[pair[0]] | clusters[pair[1]]
    complement = ((1 << n) - 1) ^ side
    return min(side, complement)


def run_nj(n, values):
    labels = tuple(range(1, n + 1))
    clusters = {a: 1 << (a - 1) for a in labels}
    distances = dict(zip(pair_order(n), map(F, values), strict=True))
    trace = []
    splits = set()
    while len(labels) > 3:
        def d(i, j):
            return distances[min(i, j), max(i, j)]

        row = {a: sum(d(a, b) for b in labels if a != b) for a in labels}
        pair = min(combinations(labels, 2),
                   key=lambda ab: ((len(labels) - 2) * d(*ab) - row[ab[0]] - row[ab[1]], ab))
        a, b = pair
        split_key = split(clusters, pair, n)
        trace.append(pair)
        splits.add(split_key)
        reduced = tuple(i for i in labels if i not in pair)
        merged = labels[-1] + 1
        distances = {(i, j): d(i, j) for i, j in combinations(reduced, 2)} | {
            (i, merged): (d(a, i) + d(b, i) - d(a, b)) / 2 for i in reduced
        }
        clusters[merged] = clusters[a] | clusters[b]
        labels = (*reduced, merged)
    return tuple(trace), frozenset(splits)


def add(left, right):
    return tuple(a + b for a, b in zip(left, right, strict=True))


def scale(k, vector):
    return tuple(k * a for a in vector)


def sub(left, right):
    return add(left, scale(-1, right))


def q_forms(labels, distances):
    zero = (F(0),) * len(next(iter(distances.values())))
    row = dict.fromkeys(labels, zero)
    for (i, j), coefficient in distances.items():
        row[i] = add(row[i], coefficient)
        row[j] = add(row[j], coefficient)
    return {ab: sub(scale(len(labels) - 2, form), add(row[ab[0]], row[ab[1]]))
            for ab, form in distances.items()}


def basis_distances(n):
    order = pair_order(n)
    return {pair: tuple(F(i == j) for i in range(len(order))) for j, pair in enumerate(order)}


def reduce_forms(labels, distances, chosen):
    def d(i, j):
        return distances[min(i, j), max(i, j)]

    a, b = chosen
    merged = labels[-1] + 1
    reduced = tuple(i for i in labels if i not in chosen)
    updated = {(i, j): d(i, j) for i, j in combinations(reduced, 2)}
    for i in reduced:
        updated[i, merged] = scale(F(1, 2), sub(add(d(a, i), d(b, i)), d(a, b)))
    return (*reduced, merged), updated


def history_cells(n):
    def visit(labels, distances, clusters, trace, rows, splits):
        if len(labels) == 3:
            yield trace, rows, splits
            return
        forms = q_forms(labels, distances)
        for pair, selected in forms.items():
            comparisons = tuple((sub(other, selected), competitor < pair)
                                for competitor, other in forms.items() if competitor != pair)
            next_labels, next_distances = reduce_forms(labels, distances, pair)
            next_clusters = clusters | {next_labels[-1]: clusters[pair[0]] | clusters[pair[1]]}
            yield from visit(next_labels, next_distances, next_clusters, (*trace, pair),
                             rows + comparisons, splits | {split(clusters, pair, n)})

    labels = tuple(range(1, n + 1))
    clusters = {i: 1 << (i - 1) for i in labels}
    return list(visit(labels, basis_distances(n), clusters, (), (), frozenset()))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def accepts(rows, values):
    return all((value := dot(form, values)) > 0 or (value == 0 and not strict)
               for form, strict in rows)


def check_proceedings():
    distances = basis_distances(5)
    forms = q_forms(tuple(range(1, 6)), distances)
    reduced, distances = reduce_forms(tuple(range(1, 6)), distances, (4, 5))
    second = q_forms(reduced, distances)
    assert second[1, 2] == second[3, 6]
    derived = {sub(row, forms[4, 5]) for row in forms.values()}
    derived |= {sub(row, second[1, 2]) for row in second.values()}
    derived.discard((F(0),) * 10)
    half = F(1, 2)
    printed = {
        (1, -1, -1, 0, 0, 1, 0, 0, 1, -1),
        (-1, 1, -1, 0, 1, 0, 0, 1, 0, -1),
        (-1, -1, 1, 1, 0, 0, 1, 0, 0, -1),
        (-1, -1, 0, 2, 0, 0, 0, 1, 1, -2),
        (-1, 0, -1, 0, 2, 0, 1, 0, 1, -2),
        (0, -1, -1, 0, 0, 2, 1, 1, 0, -2),
        (-1, -1, 0, 0, 1, 1, 2, 0, 0, -2),
        (-1, 0, -1, 1, 0, 1, 0, 2, 0, -2),
        (0, -1, -1, 1, 1, 0, 0, 0, 2, -2),
        (-1, 1, 0, 0, half, -half, 0, half, -half, 0),
        (-1, 0, 1, half, 0, -half, half, 0, -half, 0),
    }
    assert derived == printed
    omitted = {row for row in printed if row[0] == row[-1] == -1}
    facets = printed - omitted
    assert all(any(add(a, scale(2, b)) == row for a in facets for b in facets)
               for row in omitted)
    order = pair_order(5)
    for label in range(1, 6):
        shift = tuple(int(label in ab) for ab in order)
        assert all(dot(row, shift) == 0 for row in printed)
    return (F(2), F(3), F(3), F(4), F(4), F(3), F(4), F(4), F(3), F(2))


def check_histories(n, mean=None):
    rng = Random(27519 + n)
    cells = history_cells(n)
    pairs = pair_order(n)
    base = mean if mean is not None else (F(0),) * len(pairs)
    scales = tuple(F(i + 1, i + 2) for i in range(len(pairs)))
    fixtures = [base, (F(0),) * len(pairs)]
    for _ in range(12):
        standardized = tuple(F(rng.randrange(-7, 8), 3) for _ in pairs)
        data = add(base, tuple(a * z for a, z in zip(scales, standardized, strict=True)))
        direct_trace, direct_splits = run_nj(n, data)
        candidates = [(trace, splits) for trace, rows, splits in cells if accepts(rows, data)]
        assert candidates == [(direct_trace, direct_splits)]
        rows = next(rows for trace, rows, _ in cells if trace == direct_trace)
        assert all(dot(normal, data) == dot(normal, base) +
                   dot(tuple(a * v for a, v in zip(scales, normal, strict=True)), standardized)
                   for normal, _ in rows)
        fixtures.append(data)
    for data in fixtures:
        shifts = {i: F(i, 7) for i in range(1, n + 1)}
        shifted = tuple(v + shifts[i] + shifts[j] for v, (i, j) in zip(data, pairs, strict=True))
        expected = run_nj(n, data)
        assert run_nj(n, shifted) == expected
        assert [(trace, splits) for trace, rows, splits in cells if accepts(rows, data)] == [expected]


if __name__ == "__main__":
    five_taxon_mean = check_proceedings()
    for n in (4, 5, 6):
        check_histories(n, five_taxon_mean if n == 5 else None)
    print("Verified the published five-taxon inequalities, exact history partition, and heteroscedastic pullbacks")
