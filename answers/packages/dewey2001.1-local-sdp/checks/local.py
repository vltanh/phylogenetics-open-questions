"""Exact reference implementation of the normalized local SDP recurrence."""
from fractions import Fraction
from itertools import product


def predecessors(i, j):
    if i and j:
        yield i - 1, j - 1
        yield from ((u, j - 1) for u in range(i - 1))
        yield from ((i - 1, v) for v in range(j - 1))


def table(n, m, pair, gap, starts, minimum):
    """Mapping (i,j,k) -> (sum, count), where k caps the paired length."""
    data = {}
    for i, j in product(range(n), range(m)):
        for k in range(1, minimum + 1):
            branches = list(choices(i, j, k, pair, gap, starts, minimum, data))
            data[i, j, k] = (sum(weight * value for _, weight, value, _ in branches),
                             sum(count for _, _, _, count in branches))
    return data


def choices(i, j, k, pair, gap, starts, minimum, data):
    emission = pair[i, j]
    if k == 1 and (i, j) in starts:
        yield None, emission, 1, 1
    prior_counts = []
    if k > 1:
        prior_counts.append(k - 1)
    if k == minimum:
        prior_counts.append(k)
    for u, v in predecessors(i, j):
        step = emission * gap(u, v, i, j)
        for prior in prior_counts:
            value, cardinality = data[u, v, prior]
            if cardinality:
                yield (u, v, prior), step, value, cardinality


def decode(n, m, pair, gap, starts, ends, minimum=1, threshold=None):
    """Return endpoint mean, displayed paired coordinates and exact path weight."""
    if minimum < 1:
        raise ValueError("minimum must be positive")
    if minimum > min(n, m):
        return None
    data = table(n, m, pair, gap, starts, minimum)
    best = None
    for i, j in ends:
        key = (i, j, minimum)
        total, cardinality = data[key]
        if cardinality:
            mean = Fraction(total, cardinality)
            if best is None or mean > best[0] or (mean == best[0] and key < best[1]):
                best = mean, key
    if best is None or (threshold is not None and best[0] <= threshold):
        return None
    mean, node = best
    path = []
    weight = Fraction(1)
    while node is not None:
        i, j, k = node
        path.append((i, j))
        branches = choices(i, j, k, pair, gap, starts, minimum, data)
        node, step, _, _ = max(branches, key=lambda b: Fraction(b[1] * b[2], b[3]))
        weight *= step
    return mean, tuple(reversed(path)), weight


def convolution_schedule(n, m, pair, gx, gy, starts, minimum, multiply):
    """Same tables using the paper's row schedule and polynomial multiplication.

    gx[d], gy[d] weigh a displacement d with d-1 unpaired sites, for d>=2.
    Supply any exact polynomial multiplier. The verification uses schoolbook
    multiplication to test the schedule independently of the multiplier.
    """
    all_data = []
    for weighted in (True, False):
        data = {}
        pending = {(i, j, k): 0 for i, j, k in
                   product(range(n), range(m), range(1, minimum + 1))}
        x = [0, 0] + [gx[d] if weighted else 1 for d in range(2, n)]
        y = [0, 0] + [gy[d] if weighted else 1 for d in range(2, m)]

        def fill(lo, hi):
            if hi - lo == 1:
                horizontal = {}
                if lo:
                    for k in range(1, minimum + 1):
                        horizontal[k] = multiply([data[lo - 1, j, k] for j in range(m)], y)
                for j, k in product(range(m), range(1, minimum + 1)):
                    total = int(k == 1 and (lo, j) in starts)
                    if lo and j:
                        priors = ([k - 1] if k > 1 else []) + ([k] if k == minimum else [])
                        for p in priors:
                            total += pending[lo, j, p] + horizontal[p][j] + data[lo - 1, j - 1, p]
                    data[lo, j, k] = total * (pair[lo, j] if weighted else 1)
                return
            mid = (lo + hi) // 2
            fill(lo, mid)
            for j, k in product(range(1, m), range(1, minimum + 1)):
                coeff = [data[i, j - 1, k] for i in range(lo, mid)]
                accum = multiply(coeff, x[:hi - lo])
                for i in range(mid, hi):
                    pending[i, j, k] += accum[i - lo]
            fill(mid, hi)

        if n and m:
            fill(0, n)
        all_data.append(data)
    return {key: (val, all_data[1][key]) for key, val in all_data[0].items()}
