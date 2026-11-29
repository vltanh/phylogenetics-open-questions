"""Check sharp fixed-topology examples and exact topology margins. Python 3.10+, SciPy."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.optimize import linprog

# Each labelled tree occurs once by inserting its newest taxon on an edge.
trees = run_path(str(Path(__file__).resolve().parents[1] / 'dowden2010.3-definitive-quartets' / 'verify.py'))['trees']


def describe(edges, n):
    adjacent = defaultdict(list)
    for u, v in edges:
        adjacent[u].append(v)
        adjacent[v].append(u)

    def leaves(v, parent):
        if v >= 0:
            return 1 << v
        return sum(leaves(w, v) for w in adjacent[v] if w != parent)

    def rooted(v, parent):
        return '(' + ''.join(sorted(rooted(w, v) for w in adjacent[v] if w != parent)) + ')'

    partitions = [[leaves(w, v) for w in adjacent[v]] for v in adjacent if v < 0]
    full = (1 << n)-1
    splits = {min(s, s ^ full) for blocks in partitions for s in blocks if 1 < s.bit_count() < n-1}
    shape = min(rooted(v, None) for v in adjacent if v < 0)
    return sorted(splits), partitions, shape


def minimal_covers(partitions, n, pairs):
    families = {0}
    index = {pair: i for i, pair in enumerate(pairs)}
    for blocks in partitions:
        leaves = [[i for i in range(n) if s >> i & 1] for s in blocks]
        triangles = {sum(1 << index[tuple(sorted(pair))] for pair in combinations(t, 2))
                     for t in product(*leaves)}
        options = {old | tri for old in families for tri in triangles}
        # All remaining operations take unions. A dominated partial union can be dropped.
        families = {s for s in options if not any(t != s and t & s == t for t in options)}
    return sorted(families)


def incidence(splits, pairs):
    return np.array([[((s >> a) ^ (s >> b)) & 1 for s in splits] for a, b in pairs], dtype=int)


def rational_vector(xs):
    return [Fraction(float(x)).limit_denominator(10**6) for x in xs]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b) if x and y), Fraction(0))


def margin(target, rival, pendant):
    """For binary rivals, compute and independently certify the closed-cone optimum."""
    m, internal = target.shape
    n = pendant.shape[1]
    matrix = np.hstack((target, -rival, pendant))
    offset = target.sum(axis=1)
    inequalities = np.column_stack((np.vstack((matrix, -matrix)), -np.ones(2*m)))
    result = linprog(np.r_[np.zeros(matrix.shape[1]), 1.0], A_ub=inequalities,
                     b_ub=np.r_[-offset, offset], bounds=[(0, None)]*(2*internal) +
                     [(None, None)]*n + [(0, None)], method='highs')
    if not result.success:
        raise ArithmeticError(result.message)
    # HiGHS supplies candidate witnesses. Only exact rational comparisons determine the answer.
    primal = rational_vector(result.x[:-1])
    dual = rational_vector(-result.ineqlin.marginals[:m] + result.ineqlin.marginals[m:])
    assert all(w >= 0 for w in primal[:2*internal])
    assert sum(map(abs, dual)) <= 1
    a = matrix.tolist()
    h = offset.tolist()
    dual_columns = [dot(dual, column) for column in zip(*a)]
    assert all(w >= 0 for w in dual_columns[:2*internal]) and not any(dual_columns[2*internal:])
    lower = dot(dual, h)
    upper = max(abs(t+dot(row, primal)) for t, row in zip(h, a))
    assert lower == upper and lower > 0, (lower, upper)
    return lower


def check_margins(n):
    pairs = list(combinations(range(n), 2))
    data = [describe(t, n) for t in trees(n)]
    representatives = {}
    for i, (_, _, shape) in enumerate(data):
        representatives.setdefault(shape, i)
    internal = [incidence(s, pairs) for s, _, _ in data]
    pendant = incidence([1 << i for i in range(n)], pairs)
    histograms = []
    for r in representatives.values():
        cover_list = minimal_covers(data[r][1], n, pairs)
        hist = Counter()
        for cover in cover_list:
            row = [j for j in range(len(pairs)) if cover >> j & 1]
            a = internal[r][row]
            p = pendant[row]
            values = [margin(a, z[row], p) for j, z in enumerate(internal) if j != r]
            hist[min(values)] += 1
        print(n, data[r][2], dict(sorted(hist.items())), flush=True)
        histograms.append(hist)
    expected = {
        4: [{Fraction(1, 2): 4}],
        5: [{Fraction(1, 2): 16, Fraction(1, 3): 8}],
        6: [{Fraction(1, 2): 64, Fraction(1, 3): 96},
            {Fraction(1, 2): 76, Fraction(1, 3): 108, Fraction(1, 4): 8}],
    }
    assert histograms == expected[n]


def check_examples():
    for n in range(3, 41):
        pairs = list(combinations(range(n), 2))
        coords = [max(0, min(i-1, n-3)) for i in range(n)]
        pendants = [Fraction(1, 2) if i in (0, n-1) else Fraction(-3, 2) for i in range(n)]
        difference = {(i, j): pendants[i]+pendants[j]+2*abs(coords[i]-coords[j]) for i, j in pairs}
        cover = [(i, j) for i, j in pairs if j-i <= 2]
        assert len(cover) == 2*n-3
        assert all(difference[i, j] == 2*(j-i)-3 for i, j in pairs)
        assert max(abs(difference[e]) for e in cover) == 1
        assert difference[0, n-1] == max(map(abs, difference.values())) == 2*n-5
    print('Sharp caterpillars checked through 40 taxa.', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--max-leaves', type=int, choices=[4, 5, 6], default=5)
    options = parser.parse_args()
    check_examples()
    for order in range(4, options.max_leaves+1):
        check_margins(order)
