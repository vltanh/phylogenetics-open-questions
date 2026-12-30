"""Check the pair-projected scoring and the cubic graph benchmark on synthetic words."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def projected_runs(columns):
    runs = []
    side = None
    length = 0
    for left, right in columns:
        if left == right == '-':
            continue
        current = 0 if left == '-' else 1 if right == '-' else None
        if current != side and side is not None:
            runs.append(length)
        length = (length + 1 if current == side else 1) if current is not None else 0
        side = current
    if side is not None:
        runs.append(length)
    return runs


def pair_score(left, right, tariff):
    pairs = list(zip(left, right, strict=True))
    mismatches = sum(pair in [('A', 'T'), ('T', 'A')] for pair in pairs)
    return mismatches + sum(tariff(length) for length in projected_runs(pairs))


def score(rows, tariff):
    return sum(pair_score(left, right, tariff) for left, right in combinations(rows, 2))


def graph_words(k, edges, block, mirror):
    words = [bytearray(b'C' * (2 * (len(edges) * block + k * mirror))) for _ in range(2*k)]
    offset = 1
    for (i, j), width in [(edge, block) for edge in edges] + [((i, k+i), mirror) for i in range(k)]:
        end = offset + 2 * width
        words[i][offset:end:2] = b'A' * width
        words[j][offset:end:2] = b'T' * width
        offset = end
    return [word.decode('ascii') for word in words]


def benchmark(words, cut):
    shifts = cut + tuple(1 - value for value in cut)
    return ['-' + word if s else word + '-' for s, word in zip(shifts, words, strict=True)]


def support_classes(rows):
    classes = {}
    for i, row in enumerate(rows):
        occupied = tuple(index for index, letter in enumerate(row) if letter != '-')
        classes.setdefault(occupied, []).append(i)
    return sorted(classes.values(), key=len, reverse=True)


def check_decoding(rows, k, edges, block, mirror, value):
    classes = support_classes(rows)
    group = {row: i for i, members in enumerate(classes) for row in members}
    if value >= mirror:
        return
    assert all(len(members) <= k for members in classes)
    cross = sum(len(left) * len(right) for left, right in combinations(classes, 2))
    assert 2 * (cross - k*k) == sum(len(group) * (k-len(group)) for group in classes)
    residual = sum(len(group) for group in classes[2:])
    assert 6 * (cross - k*k) >= k * residual
    static_edges = sum(group[i] == group[j] for i, j in edges)
    decoded_uncut = sum((group[i] == 0) == (group[j] == 0) for i, j in edges)
    assert decoded_uncut <= static_edges + 3 * residual
    assert value >= 4 * cross + block * static_edges
    assert value >= 4 * k*k + block * decoded_uncut


def checking_runs():
    assert projected_runs(zip('---C--AC', 'C-C-CAC-')) == [2, 1, 2, 1]
    assert projected_runs(zip('A--C', 'AC-C')) == [1]
    assert projected_runs(zip('A--C', 'T--A')) == []
    assert projected_runs(zip('-A', 'T-')) == [1, 1]


def checking_benchmarks():
    k = 12
    edges = sorted({tuple(sorted((i, (i + 1) % k))) for i in range(k)} |
                   {(i, i + k // 2) for i in range(k // 2)})
    assert set(Counter(i for edge in edges for i in edge).values()) == {3}
    block, mirror = k // 6, k**3
    cuts = list(product((0, 1), repeat=k))
    cuts.sort(key=lambda cut: sum(cut[i] == cut[j] for i, j in edges))
    unit = lambda length: 2
    capped = lambda length: 2 + min(length - 1, 3)
    rational = lambda length: 2 + min(Fraction(length - 1, 3), Fraction(2, 3))
    words = graph_words(k, edges, block, mirror)
    for cut, tariff in [(cuts[0], capped), (cuts[len(cuts)//3], unit), (cuts[-1], rational)]:
        rows = benchmark(words, cut)
        value = score(rows, tariff)
        assert value == 4 * k*k + block * sum(cut[i] == cut[j] for i, j in edges)
        check_decoding(rows, k, edges, block, mirror, value)
    base = benchmark(words, cuts[0])
    rows = [row + '-' if i not in (0, k) else '-' + row for i, row in enumerate(base)]
    value = score(rows, capped)
    assert value >= score(rows, unit)
    assert value < mirror and len(support_classes(rows)) > 2
    check_decoding(rows, k, edges, block, mirror, value)
    # A smaller graph word fixture exercises internal gaps and terminal runs of length two.
    abstract = ['AC-T-', 'A--TC', '-ACT-', 'T-A-C']
    assert score(abstract, capped) > score(abstract, unit)


if __name__ == '__main__':
    checking_runs()
    checking_benchmarks()
    print('Projected runs, exact cubic benchmarks, and static-class decoder inequalities passed.')
