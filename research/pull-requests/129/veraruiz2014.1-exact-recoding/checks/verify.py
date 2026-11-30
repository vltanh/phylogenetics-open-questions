#!/usr/bin/env python3
"""Exact rational reference algorithms and independent small-instance checks.
No Lean invocation; all theorem claims remain source-audited drafts.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
import json
from pathlib import Path


def rank_one(v, epsilon=None):
    v = list(map(F, v))
    n = len(v)
    if epsilon is None:
        epsilon = F(1, 2 * (1 + max(abs(x) for x in v) ** 2))
    return [[1 + epsilon * x * y - (n if i == j else 0)
             for j, y in enumerate(v)] for i, x in enumerate(v)]


def lumpable(q, labels):
    """O(n^2) arithmetic test of a prescribed partition, with a witness on failure."""
    groups = sorted(set(labels))
    first = {}
    for i, group in enumerate(labels):
        totals = {target: F(0) for target in groups}
        for j, target in enumerate(labels):
            totals[target] += q[i][j]
        rates = tuple(totals[target] for target in groups)
        if group in first and first[group][1] != rates:
            return False, (first[group][0], i, first[group][1], rates)
        first[group] = (i, rates)
    return True, None


def rank_classification(v, labels):
    groups = sorted(set(labels))
    zero = all(sum(x for x, g in zip(v, labels) if g == a) == 0 for a in groups)
    constant = all(len({x for x, g in zip(v, labels) if g == a}) == 1 for a in groups)
    return zero or constant


def partitions(n):
    """Canonical restricted-growth strings, hence each set partition exactly once."""
    if not n:
        yield ()
        return
    def extend(prefix):
        if len(prefix) == n:
            yield tuple(prefix)
        else:
            for c in range(max(prefix) + 2):
                yield from extend(prefix + [c])
    yield from extend([0])


def encode_subset_sum(a, target, eta=F(1, 2)):
    a = list(map(int, a))
    total = sum(a)
    assert all(x > 0 for x in a) and 0 < target < total
    assert 0 < eta < 1
    height = 2 * total + 1
    v = a + [total + 1, -target, target - height]
    epsilon = eta / (2 * height * height)
    return v, rank_one(v, epsilon)


def bounded_compositions(total, bounds):
    if not bounds:
        if total == 0:
            yield ()
        return
    for x in range(min(total, bounds[0]) + 1):
        for rest in bounded_compositions(total - x, bounds[1:]):
            yield (x,) + rest


def tables(rows, cols):
    """All nonnegative integer tables with prescribed row and column margins."""
    if not rows:
        if not any(cols):
            yield ()
        return
    for row in bounded_compositions(rows[0], cols):
        remain = tuple(c - x for c, x in zip(cols, row))
        for rest in tables(rows[1:], remain):
            yield (row,) + rest


def pearson(table):
    rows = [sum(r) for r in table]
    if not table:
        return F(0)
    cols = [sum(r[j] for r in table) for j in range(len(table[0]))]
    n = sum(rows)
    return sum((F((table[i][j] * n - r * c) ** 2, n * r * c)
                for i, r in enumerate(rows) for j, c in enumerate(cols) if n * r * c), F(0))


def conditional_distribution(observed, source_labels):
    """Exact distribution of the stratified statistic over uniform sequence fibres.

    A count table is weighted by the number of site assignments producing it;
    count tables themselves are NOT sampled uniformly.
    """
    distributions = []
    for a in sorted(set(source_labels)):
        stratum = tuple(tuple(row) for row, g in zip(observed, source_labels) if g == a)
        rows = tuple(sum(r) for r in stratum)
        cols = tuple(sum(row[j] for row in stratum) for j in range(len(observed[0])))
        dist = Counter()
        for candidate in tables(rows, cols):
            weight = prod(factorial(r) for r in rows) // prod(factorial(x) for row in candidate for x in row)
            dist[pearson(candidate)] += weight
        assert sum(dist.values()) == factorial(sum(rows)) // prod(factorial(c) for c in cols)
        distributions.append(dist)
    combined = Counter({F(0): 1})
    for dist in distributions:
        next_dist = Counter()
        for t, w in combined.items():
            for s, v in dist.items():
                next_dist[t + s] += w * v
        combined = next_dist
    return combined


def exact_pvalue(observed, source_labels):
    groups = sorted(set(source_labels))
    statistic = sum((pearson([r for r, g in zip(observed, source_labels) if g == a]) for a in groups), F(0))
    distribution = conditional_distribution(observed, source_labels)
    return F(sum(w for t, w in distribution.items() if t >= statistic), sum(distribution.values()))


def observed_table(source, target, nstates, ngroups):
    table = [[0] * ngroups for _ in range(nstates)]
    for x, y in zip(source, target):
        table[x][y] += 1
    return table


def check_all():
    report = {}
    count = 0
    for n in range(2, 6):
        ps = list(partitions(n))
        for v in product((-1, 0, 1), repeat=n):
            q = rank_one(v)
            for labels in ps:
                assert lumpable(q, labels)[0] == rank_classification(v, labels), (v, labels)
                count += 1
    report['rank_one_partition_instances'] = count

    count = 0
    for n in range(1, 5):
        for a in product(range(1, 4), repeat=n):
            for target in range(1, sum(a)):
                v, q = encode_subset_sum(a, target)
                assert sum(v) == 0 and len(set(v)) >= 3
                assert all(sum(row) == 0 for row in q)
                assert all(q[i][j] > 0 and q[i][j] == q[j][i]
                           for i in range(len(v)) for j in range(len(v)) if i != j)
                for i in range(len(v)):
                    for j in range(len(v)):
                        base = 1 - (len(v) if i == j else 0)
                        assert abs(q[i][j] - base) <= F(1, 4)
                exists_subset = any(sum(x for x, z in zip(a, bits) if z) == target
                                    for bits in product((False, True), repeat=n))
                exists_recoding = False
                for rest in product((0, 1), repeat=len(v) - 1):
                    labels = (0,) + rest
                    if len(set(labels)) == 1:
                        continue
                    zero = all(sum(x for x, g in zip(v, labels) if g == a) == 0 for a in (0, 1))
                    if n <= 2:
                        assert zero == lumpable(q, labels)[0]
                    exists_recoding |= zero
                assert exists_subset == exists_recoding, (a, target)
                count += 1
    report['subset_sum_instances'] = count

    v = list(range(1, 19)) + [-57, -114]
    group0 = set(range(9)) | {11, 18}  # values 1..9, 12, and -57
    labels = [0 if i in group0 else 1 for i in range(20)]
    assert sum(v) == 0 and sum(v[i] for i in group0) == 0
    assert lumpable(rank_one(v), labels)[0]
    report['twenty_state_example_block_sizes'] = [len(group0), 20-len(group0)]

    # Every sequence fibre, with ties, for a six-site four-state example.
    source = (0, 0, 1, 1, 2, 3)
    source_labels = (0, 0, 1, 1)
    q = ((F(1, 4), F(3, 4)), (F(2, 5), F(3, 5)))
    fibres = defaultdict(list)
    weighted_outcomes = []
    for y in product((0, 1), repeat=len(source)):
        table = observed_table(source, y, 4, 2)
        key = tuple(sum(table[i][j] for i in range(4) if source_labels[i] == a)
                    for a in (0, 1) for j in (0, 1))
        w = prod(q[source_labels[x]][c] for x, c in zip(source, y))
        p = exact_pvalue(table, source_labels)
        fibres[key].append((y, table, w, p))
        weighted_outcomes.append((w, p))
    for rows in fibres.values():
        assert len({row[2] for row in rows}) == 1
        observed_dist = Counter()
        for _, table, _, p in rows:
            t = sum((pearson([r for r, g in zip(table, source_labels) if g == a]) for a in (0,1)),F(0))
            observed_dist[t] += 1
        assert conditional_distribution(rows[0][1], source_labels) == observed_dist
        for threshold in {F(0), F(1)} | {row[3] for row in rows}:
            assert F(sum(row[3] <= threshold for row in rows), len(rows)) <= threshold
    assert sum(w for w,p in weighted_outcomes) == 1
    for threshold in {F(0), F(1,20), F(1,10), F(1,2), F(1)} | {p for w,p in weighted_outcomes}:
        assert sum(w for w,p in weighted_outcomes if p <= threshold) <= threshold
    report['conditional_sequence_outcomes'] = len(weighted_outcomes)
    report['conditional_margin_fibres'] = len(fibres)
    report['status'] = 'all exact rational checks passed; Lean was not compiled'
    return report


if __name__ == '__main__':
    result = check_all()
    print(json.dumps(result, indent=2))
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
