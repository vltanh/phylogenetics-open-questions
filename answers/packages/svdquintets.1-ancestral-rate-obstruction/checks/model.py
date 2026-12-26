"""Exact JC69/MSC Fourier calculations; standard library only.

Time is in multiples of log(2), pairwise coalescence rate is one, and JC
decay rates are positive integers. A charge is an element of Z_2 x Z_2,
encoded by 0,1,2,3 with bitwise XOR as its group operation.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


def xor_all(xs):
    out = 0
    for x in xs:
        out ^= x
    return out


def charge_counts(xs):
    return tuple(xs.count(i) for i in (1, 2, 3))


def add_charge(state, charge):
    return tuple(n + int(charge == i) for i, n in enumerate(state, 1))


def count_moves(state):
    """Six aggregated Kingman pair types, including their multiplicities."""
    out = []
    for i in range(3):
        if state[i] >= 2:
            nxt = list(state)
            nxt[i] -= 2
            out.append((state[i] * (state[i] - 1) // 2, tuple(nxt)))
    for i, j in combinations(range(3), 2):
        if state[i] and state[j]:
            nxt = list(state)
            nxt[i] -= 1
            nxt[j] -= 1
            nxt[3 - i - j] += 1
            out.append((state[i] * state[j], tuple(nxt)))
    return out


def exit_rate(state, rate):
    k = sum(state)
    return k * (k - 1) // 2 + rate * k


@lru_cache(None)
def root_count(state):
    if not sum(state):
        return F(1)
    return sum((m * root_count(t) for m, t in count_moves(state)), F(0)) / exit_rate(state, 1)


def edge_expression(state, rate, terminal, cache=None):
    """Backward first-event recurrence as an exponential polynomial.

    The result maps lambda to its rational coefficient of exp(-lambda*t).
    Convolution with the first-event density uses
      (exp(-b*t)-exp(-a*t))/(a-b).
    Every positive-rate merge strictly lowers the exit rate, so a != b.
    """
    if cache is None:
        cache = {}
    if state in cache:
        return cache[state]
    a = exit_rate(state, rate)
    out = defaultdict(F)
    out[a] = terminal(state)
    for multiplicity, nxt in count_moves(state):
        for b, coefficient in edge_expression(nxt, rate, terminal, cache).items():
            assert a > b
            delta = F(multiplicity) * coefficient / (a - b)
            out[b] += delta
            out[a] -= delta
    cache[state] = dict(out)
    return cache[state]


def edge_count(state, rate, terminal, time=1):
    return sum((coefficient / 2 ** (exponent * time)
                for exponent, coefficient in edge_expression(state, rate, terminal).items()), F(0))


@lru_cache(None)
def reduced_count(g, ancestral_rate=2):
    """Caterpillar Fourier moment with pendant attenuation removed."""
    if xor_all(g):
        return F(0)
    a, b, c, d, e = g
    root_terminal = lambda st: root_count(add_charge(st, a))
    b_terminal = lambda st: edge_count(add_charge(st, b), ancestral_rate, root_terminal)
    c_terminal = lambda st: edge_count(add_charge(st, c), 1, b_terminal)
    return edge_count(charge_counts([d, e]), 1, c_terminal)


# A separate forward implementation retains individual nonzero charges.
@lru_cache(None)
def individual_moves(charges):
    out = defaultdict(int)
    for i, j in combinations(range(len(charges)), 2):
        merged = charges[i] ^ charges[j]
        nxt = tuple(sorted([charges[k] for k in range(len(charges)) if k not in (i, j)]
                           + ([merged] if merged else [])))
        out[nxt] += 1
    return dict(out)


def individual_exit(charges, rate):
    k = len(charges)
    return k * (k - 1) // 2 + rate * k


@lru_cache(None)
def descendants(charges):
    found = {charges}
    for nxt in individual_moves(charges):
        found.update(descendants(nxt))
    return tuple(sorted(found, key=lambda x: (-len(x), x)))


@lru_cache(None)
def forward_edge(charges, rate, time=1):
    coefficients = {charges: {individual_exit(charges, rate): F(1)}}
    for cur in descendants(charges):
        for nxt, multiplicity in individual_moves(cur).items():
            target_exit = individual_exit(nxt, rate)
            target = coefficients.setdefault(nxt, defaultdict(F))
            for exponent, coefficient in coefficients[cur].items():
                assert target_exit < exponent
                value = coefficient * multiplicity / (target_exit - exponent)
                target[exponent] += value
                target[target_exit] -= value
    return {q: sum((v / 2 ** (k * time) for k, v in row.items()), F(0))
            for q, row in coefficients.items()}


@lru_cache(None)
def root_individual(charges):
    if not charges:
        return F(1)
    return sum((m * root_individual(nxt) for nxt, m in individual_moves(charges).items()), F(0)) / individual_exit(charges, 1)


def up(distribution, rate, time):
    out = defaultdict(F)
    for charges, probability in distribution.items():
        for nxt, weight in forward_edge(charges, rate, time).items():
            out[nxt] += probability * weight
    return out


def combine(left, right):
    out = defaultdict(F)
    for a, pa in left.items():
        for b, pb in right.items():
            out[tuple(sorted(a + b))] += pa * pb
    return out


TREE = (0, (1, (2, (3, 4, 1), 2), 3), 4)
PENDANT_TIMES = (4, 3, 2, 1, 1)


def tree_height(tree):
    return 0 if isinstance(tree, int) else tree[2]


def subtree_distribution(tree, g, ancestral_rate):
    if isinstance(tree, int):
        return {(g[tree],) if g[tree] else (): F(1)}
    left, right, height = tree
    sides = []
    for child in (left, right):
        rate = ancestral_rate if not isinstance(child, int) and child[2] == 3 else 1
        sides.append(up(subtree_distribution(child, g, ancestral_rate), rate,
                        height - tree_height(child)))
    return combine(*sides)


@lru_cache(None)
def actual_forward(g, ancestral_rate=2):
    if xor_all(g):
        return F(0)
    return sum((p * root_individual(q)
                for q, p in subtree_distribution(TREE, g, ancestral_rate).items()), F(0))


def pendant_factor(g):
    return F(1, 2 ** sum(t for t, charge in zip(PENDANT_TIMES, g) if charge))


def matrix_rank(matrix):
    rows = [list(map(F, row)) for row in matrix]
    pivots = []
    for col in range(len(rows[0])):
        pivot = next((i for i in range(len(pivots), len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        k = len(pivots)
        rows[k], rows[pivot] = rows[pivot], rows[k]
        divisor = rows[k][col]
        rows[k] = [v / divisor for v in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[k])]
        pivots.append(col)
        if len(pivots) == len(rows):
            break
    return len(pivots), pivots


def determinant(matrix):
    rows = [list(map(F, row)) for row in matrix]
    result = F(1)
    for k in range(len(rows)):
        pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
        if pivot is None:
            return F(0)
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            result = -result
        divisor = rows[k][k]
        result *= divisor
        for i in range(k + 1, len(rows)):
            factor = rows[i][k] / divisor
            for j in range(k + 1, len(rows)):
                rows[i][j] -= factor * rows[k][j]
            rows[i][k] = F(0)
    return result


def flatten(moment, pair):
    rest = [i for i in range(5) if i not in pair]
    out = []
    for a in product(range(4), repeat=2):
        row = []
        for b in product(range(4), repeat=3):
            g = [0] * 5
            for i, x in zip(pair, a):
                g[i] = x
            for i, x in zip(rest, b):
                g[i] = x
            row.append(moment(tuple(g)))
        out.append(row)
    return out


ROWS_ZERO = [(i, i) for i in range(4)]
COLS_ZERO = [(0, i, i) for i in range(4)]
ROWS_ONE = [(0, 1), (1, 0), (2, 3), (3, 2)]
COLS_ONE = [(0, 0, 1), (0, 2, 3), (1, 1, 1), (1, 2, 2)]


def permute_charge(x, block):
    if not x or block == 1:
        return x
    return block if x == 1 else (1 if x == block else x)


def selected_rows(block):
    return ROWS_ZERO if not block else [tuple(permute_charge(x, block) for x in row) for row in ROWS_ONE]


def selected_columns(block):
    return COLS_ZERO if not block else [tuple(permute_charge(x, block) for x in col) for col in COLS_ONE]


def certificate_block(block, ancestral_rate=2):
    return [[reduced_count(a + b, ancestral_rate) for b in selected_columns(block)]
            for a in selected_rows(block)]
