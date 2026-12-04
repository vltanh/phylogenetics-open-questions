"""Exact small-instance implementation of box-certified super-quartet search."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product




def normalize(raw):
    denominator = sum(raw)
    return tuple(Fraction(value, denominator) for value in raw)


def split_index(quartet, pair):
    """Index the split by the partner of the first component."""
    positions = tuple(quartet.index(component) for component in pair)
    if 0 in positions:
        return max(positions) - 1
    return 5 - sum(positions)


def score_rows(state):
    rows = {pair: {} for pair in combinations(state, 2)}
    for quartet in combinations(state, 4):
        for pair in combinations(quartet, 2):
            rows[pair][quartet] = split_index(quartet, pair)
    return rows


def parent_label(pair):
    return '(' + ','.join(pair) + ')'


def merge(state, pair):
    return tuple(sorted((set(state) - set(pair)) | {parent_label(pair)}))


def contrast(boxes, left, right):
    """Exact pairwise difference bounds over independent raw-score boxes."""
    lower = upper = Fraction(0)
    for quartet in left.keys() | right.keys():
        first, second = left.get(quartet), right.get(quartet)
        if first == second:
            continue
        values = []
        for raw in product(*zip(*boxes[quartet])):
            weights = normalize(raw)
            values.append((weights[first] if first is not None else 0)
                          - (weights[second] if second is not None else 0))
        lower += min(values)
        upper += max(values)
    return lower, upper


def clean(rows):
    tightest = {}
    for coefficients, cap, strict in rows:
        coefficients = tuple(sorted((index, value) for index, value
                                    in coefficients.items() if value))
        if not coefficients:
            if cap < 0 or (cap == 0 and strict):
                return None
            continue
        scale = abs(coefficients[0][1])
        key = tuple((index, Fraction(value, scale)) for index, value in coefficients)
        bound = (Fraction(cap, scale), not strict)
        if key not in tightest or bound < tightest[key]:
            tightest[key] = bound
    return [(dict(key), cap, not weak) for key, (cap, weak) in tightest.items()]


def feasible(rows):
    """Fourier--Motzkin elimination, retaining strict inequalities."""
    rows = clean(rows)
    while rows:
        counts = defaultdict(lambda: [0, 0])
        for coefficients, _, _ in rows:
            for variable, coefficient in coefficients.items():
                counts[variable][coefficient > 0] += 1
        variable = min(counts, key=lambda key: (counts[key][0] * counts[key][1], key))
        negative, positive, absent = [], [], []
        for coefficients, cap, strict in rows:
            value = coefficients.get(variable, 0)
            if value:
                remainder = {i: c / abs(value) for i, c in coefficients.items() if i != variable}
                (positive if value > 0 else negative).append((remainder, cap / abs(value), strict))
            else:
                absent.append((coefficients, cap, strict))
        for a, aa, a_strict in negative:
            for b, bb, b_strict in positive:
                combined = {i: a.get(i, 0) + b.get(i, 0) for i in a.keys() | b.keys()}
                absent.append((combined, aa + bb, a_strict or b_strict))
        rows = clean(absent)
    return rows is not None


def inequalities(boxes, prefix):
    """Prefix is a sequence of (active state, chosen pair)."""
    forms, rows = {}, []
    for state, chosen in prefix:
        matrix = score_rows(state)
        for quartet in combinations(state, 4):
            if quartet in forms:
                continue
            lower, upper = boxes[quartet]
            if lower == upper:
                forms[quartet] = tuple((value, {}) for value in normalize(lower))
                continue
            x, y = (quartet, 0), (quartet, 1)
            forms[quartet] = ((0, {x: 1}), (0, {y: 1}), (1, {x: -1, y: -1}))
            for i in range(3):
                for j in range(3):
                    ci, vi = forms[quartet][i]
                    cj, vj = forms[quartet][j]
                    coeff = {k: lower[i] * vj.get(k, 0) - upper[j] * vi.get(k, 0)
                             for k in vi.keys() | vj.keys()}
                    rows.append((coeff, upper[j] * ci - lower[i] * cj, False))
            for constant, linear in forms[quartet]:
                rows.append(({k: -value for k, value in linear.items()}, constant, False))
        for rival, score in matrix.items():
            if rival == chosen:
                continue
            linear = defaultdict(int)
            constant = 0
            for row, sign in ((score, 1), (matrix[chosen], -1)):
                for quartet, i in row.items():
                    fixed, coeff = forms[quartet][i]
                    constant += sign * fixed
                    for variable, value in coeff.items():
                        linear[variable] += sign * value
            rows.append((linear, -constant, rival < chosen))
    return rows


def traces(initial, boxes):
    """List attainable traces using a box provider keyed by ordered quartet."""
    cached = {}

    def visit(state, prefix):
        if len(state) == 3:
            yield prefix
            return
        for quartet in combinations(state, 4):
            if quartet not in cached:
                lower, upper = boxes(quartet)
                assert all(0 < lo <= hi for lo, hi in zip(lower, upper, strict=True))
                cached[quartet] = tuple(lower), tuple(upper)
        matrix = score_rows(state)
        for pair, score in matrix.items():
            for other, rival in matrix.items():
                if pair != other:
                    _, upper = contrast(cached, score, rival)
                    if upper < 0 or (upper == 0 and other < pair):
                        break
            else:
                extension = prefix + ((state, pair),)
                if feasible(inequalities(cached, extension)):
                    yield from visit(merge(state, pair), extension)

    initial = tuple(sorted(initial))
    if len(initial) < 3 or len(set(initial)) != len(initial):
        raise ValueError('Expected at least three distinct leaf labels.')
    if any(not label or set(label) & set('(),') for label in initial):
        raise ValueError('Leaf labels cannot contain parentheses or commas.')
    yield from visit(initial, ())


def topology(initial, trace):
    """Return internal splits, which identify a fully resolved unrooted tree."""
    output = set()
    leaf_set = set(initial)
    descendants = {leaf: {leaf} for leaf in leaf_set}
    for _, pair in trace:
        merged = descendants[pair[0]] | descendants[pair[1]]
        descendants[parent_label(pair)] = merged
        side, complement = tuple(sorted(merged)), tuple(sorted(leaf_set - merged))
        output.add(min(side, complement))
    return frozenset(output)
