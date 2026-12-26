"""Pair-derived certificates and exact lazy selection of alignment triples."""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import inf


def sub(a, b):
    return int(a != b)


def compare(a, b):
    return (a > b) - (a < b)


def pair_grid(a, b):
    """Unit linear gap and substitution cost, with free equal symbols."""
    f = [[i + j for j in range(len(b) + 1)] for i in range(len(a) + 1)]
    for i, x in enumerate(a, 1):
        for j, y in enumerate(b, 1):
            f[i][j] = min(f[i - 1][j] + 1, f[i][j - 1] + 1,
                          f[i - 1][j - 1] + sub(x, y))
    return f


def trace(a, b, f):
    i, j = len(a), len(b)
    steps = []
    while i or j:
        if i and j and f[i][j] == f[i - 1][j - 1] + sub(a[i - 1], b[j - 1]):
            di, dj = 1, 1
        elif i and f[i][j] == f[i - 1][j] + 1:
            di, dj = 1, 0
        else:
            di, dj = 0, 1
        i -= di
        j -= dj
        steps.append((di, dj))
    return steps[::-1]


def before(a, b, f, suffix):
    """Minimum costs requiring residue i of a strictly before residue j of b."""
    result = [[inf] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i, x in enumerate(a, 1):
        best = inf
        for q in range(len(b)):
            after = suffix(i, q)
            best = min(best, f[i - 1][q] + 1 + after)
            if q:
                best = min(best, f[i - 1][q - 1] + sub(x, b[q - 1]) + after)
            result[i][q + 1] = best
    return result


@dataclass(frozen=True)
class Pair:
    optimum: int
    lt: list
    eq: list
    gt: list
    path: list

    def regret(self, i, j, relation):
        return (self.lt, self.eq, self.gt)[relation + 1][i][j] - self.optimum


def pair(a, b):
    f = pair_grid(a, b)
    reverse = pair_grid(a[::-1], b[::-1])

    def suffix(i, j):
        return reverse[len(a) - i][len(b) - j]

    lt = before(a, b, f, suffix)
    reverse_before = before(b, a, [list(row) for row in zip(*f)],
                            lambda j, i: suffix(i, j))
    gt = [list(row) for row in zip(*reverse_before)]
    eq = [[inf] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i, x in enumerate(a, 1):
        for j, y in enumerate(b, 1):
            eq[i][j] = f[i - 1][j - 1] + sub(x, y) + suffix(i, j)
    return Pair(f[-1][-1], lt, eq, gt, trace(a, b, f))


PAIR_POSITIONS = ((0, 1), (0, 2), (1, 2))
RELATIONS = sorted({tuple(compare(order[i], order[j]) for i, j in PAIR_POSITIONS)
                    for order in product(range(3), repeat=3)})


def witness_bound(pair_data, positions):
    return min(sum(table.regret(positions[i], positions[j], comparison)
                   for table, (i, j), comparison in zip(pair_data, PAIR_POSITIONS, order))
               for order in RELATIONS)


def pivot_buckets(path, side):
    """(start, end, paired) for each pivot residue, then its trailing bucket."""
    other = 1 - side
    start = position = 0
    buckets = []
    for step in path:
        position += step[other]
        if step[side]:
            paired = step[other]
            buckets.append((start, position - paired, paired))
            start = position
    buckets.append((start, position, 0))
    return buckets


def fixed_pivot(pivot, rows, tables, refine_gaps):
    others = [i for i in range(3) if i != pivot]
    bucket_lists = []
    for other in others:
        i, j = sorted((pivot, other))
        bucket_lists.append(pivot_buckets(tables[i, j].path, int(pivot == j)))

    symbols = (rows[others[0]], rows[others[1]])
    witnesses = set()
    cost = 0
    for pos, binding in enumerate(zip(*bucket_lists), 1):
        chunks = [row[start:end] for row, (start, end, _) in zip(symbols, binding)]
        if refine_gaps:
            cost += pair_grid(*chunks)[-1][-1]
        else:
            cost += abs(len(chunks[0]) - len(chunks[1])) + sum(
                sub(x, y) for x, y in zip(*chunks)
            )
        paired = [row[end] if has_pair else None
                  for row, (_, end, has_pair) in zip(symbols, binding)]
        cost += int(paired[0] != paired[1])
        if pos <= len(rows[pivot]):
            near = [{j for j in (end, end + 1, end + has_pair + 1) if 1 <= j <= len(row)}
                    for row, (_, end, has_pair) in zip(symbols, binding)]
            for a, b in product(*near):
                sample = [0, 0, 0]
                sample[pivot], sample[others[0]], sample[others[1]] = pos, a, b
                witnesses.add(tuple(sample))

    return cost - tables[tuple(others)].optimum, witnesses


def interval(rows, pair_data, refine_gaps=False):
    tables = dict(zip(PAIR_POSITIONS, pair_data))
    upper = inf
    candidates = set()
    for pivot in range(3):
        cost, witnesses = fixed_pivot(pivot, rows, tables, refine_gaps)
        upper = min(upper, cost)
        candidates.update(witnesses)
    lower = max((witness_bound(pair_data, w) for w in candidates), default=0)
    return lower, upper


def triple_gain(rows, pair_data):
    shape = tuple(len(row) for row in rows)
    step_types = tuple(bits for bits in product((0, 1), repeat=3) if any(bits))
    f = {(0, 0, 0): 0}
    for end in product(*(range(length + 1) for length in shape)):
        if not any(end):
            continue
        best = inf
        for bits in step_types:
            prev = tuple(pos - step for pos, step in zip(end, bits))
            if min(prev) < 0:
                continue
            column = tuple(row[pos - 1] if step else None
                           for row, pos, step in zip(rows, end, bits))
            best = min(best, f[prev] + sum(sub(column[i], column[j])
                                          for i, j in PAIR_POSITIONS))
        f[end] = best
    return f[shape] - sum(p.optimum for p in pair_data)


def pack(weights):
    """Exact branching on a reused pair of remaining positive-weight triples."""
    triples = tuple(sorted(t for t, value in weights.items() if value > 0))
    by_pair = {}
    for index, triple in enumerate(triples):
        for edge in combinations(triple, 2):
            by_pair[edge] = by_pair.get(edge, 0) | (1 << index)
    neighbors = [
        by_pair[i, j] | by_pair[i, k] | by_pair[j, k] for i, j, k in triples
    ]

    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask -= bit

    @cache
    def solve(mask):
        if not mask:
            return 0, ()
        conflict = max((owners & mask for owners in by_pair.values()),
                       key=int.bit_count)
        if conflict.bit_count() == 1:
            indices = tuple(bits(mask))
            return sum(weights[triples[i]] for i in indices), indices
        best = solve(mask & ~conflict)
        for i in bits(conflict):
            value, rest = solve(mask & ~neighbors[i])
            value += weights[triples[i]]
            if value > best[0]:
                best = value, (i,) + rest
        return best

    value, indices = solve((1 << len(triples)) - 1)
    return value, frozenset(triples[i] for i in indices)


def lazy_pack(bounds, exact_gain, limit=None, query_cost=None):
    """Return a packing, certified value interval, regret and query transcript."""
    lower = {t: ends[0] for t, ends in bounds.items()}
    upper = {t: ends[1] for t, ends in bounds.items()}
    queried = []
    costs = dict.fromkeys(bounds, 1) if query_cost is None else query_cost
    spent = 0
    while True:
        guaranteed, incumbent = pack(lower)
        sharp_upper = {t: lower[t] if t in incumbent else upper[t] for t in lower}
        adversarial, rival = pack(sharp_upper)
        regret = adversarial - guaranteed
        unresolved = [t for t in incumbent ^ rival if lower[t] < upper[t]
                      and (limit is None or spent + costs[t] <= limit)]
        if regret <= 0 or not unresolved:
            return incumbent, (guaranteed, sum(upper[t] for t in incumbent)), regret, queried
        chosen = max(unresolved, key=lambda t: (Fraction(upper[t] - lower[t], costs[t]), t))
        value = exact_gain(chosen)
        assert lower[chosen] <= value <= upper[chosen]
        lower[chosen] = upper[chosen] = value
        queried.append(chosen)
        spent += costs[chosen]
