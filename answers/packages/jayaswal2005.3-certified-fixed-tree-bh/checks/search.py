"""Exact row-cell likelihood certificates for small rooted Markov trees."""
from collections import Counter
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import count
from math import prod


def row_caps(cell):
    lower, upper = cell
    base = sum(lower)
    if base > 1 or sum(upper) < 1:
        return None
    return tuple(min(hi, 1-base+lo) for lo, hi in zip(lower, upper))


def row_max(cell, values):
    lower, upper = cell
    unused = 1-sum(lower)
    result = sum(lo*v for lo, v in zip(lower, values))
    for j in sorted(range(len(values)), key=values.__getitem__, reverse=True):
        addition = min(unused, upper[j]-lower[j])
        result += values[j]*addition
        unused -= addition
    assert unused == 0
    return result


class Problem:
    """Vertices are indexed by integers. Edges are listed in descendant-first order."""

    def __init__(self, k, root, edges, tips, data):
        self.k = k
        self.root = root
        self.edges = edges
        self.tips = tips
        counts = Counter()
        for pattern, n in data:
            if n:
                counts[tuple(pattern)] += n
        self.data = tuple(counts.items())
        self.total = sum(n for _, n in self.data)
        self.row_count = 1+k*len(edges)

    def probability(self, pattern, operation):
        k = self.k
        messages = {
            v: tuple(F(i == state) for i in range(k))
            for v, state in zip(self.tips, pattern)
        }
        for e, (parent, child) in enumerate(self.edges):
            prev = messages.get(parent, (F(1),)*k)
            messages[parent] = tuple(
                prev[i]*operation(1+e*k+i, messages[child]) for i in range(k)
            )
        return operation(0, messages[self.root])

    def likelihood(self, rows):
        def dot(i, values):
            return sum(a*b for a, b in zip(rows[i], values))
        return prod(self.probability(pattern, dot)**n for pattern, n in self.data)

    def relaxation(self, cell):
        caps = [row_caps(row) for row in cell]
        if any(row is None for row in caps):
            return None
        totals = [sum(row) for row in caps]
        rows = tuple(tuple(x/a for x in row) for row, a in zip(caps, totals))
        edge_totals = [max(totals[i:i+self.k])
                       for i in range(1, self.row_count, self.k)]
        witness = self.likelihood(rows)
        simultaneous = witness * (totals[0]*prod(edge_totals))**self.total
        def maximize(i, values):
            return row_max(cell[i], values)
        upper_caps = [self.probability(pattern, maximize) for pattern, _ in self.data]
        relaxed = capped_likelihood(upper_caps, [n for _, n in self.data])
        return rows, witness, min(simultaneous, relaxed)


def capped_likelihood(caps, counts):
    if not all(caps):
        return F(0)
    if sum(caps) <= 1:
        return prod(u**n for u, n in zip(caps, counts))
    residual = F(1)
    total_count = sum(counts)
    answer = F(1)
    order = sorted(range(len(caps)), key=lambda i: counts[i]/caps[i], reverse=True)
    for position, j in enumerate(order):
        cap, n = caps[j], counts[j]
        share = residual*n/total_count
        if share <= cap:
            # All later breakpoints are lower and are uncapped as well.
            return answer * prod((residual*counts[i]/total_count)**counts[i]
                                 for i in order[position:])
        answer *= cap**n
        total_count -= n
        residual -= cap
    raise AssertionError("some observed pattern remains uncapped")


def bisect(cell):
    _, row, j = max((hi-lo, i, j)
                    for i, (lower, upper) in enumerate(cell)
                    for j, (lo, hi) in enumerate(zip(lower, upper)))
    lower, upper = cell[row]
    half = (lower[j]+upper[j])/2
    if lower[j] == upper[j]:
        return ()
    lo2 = lower[:j] + (half,) + lower[j+1:]
    up2 = upper[:j] + (half,) + upper[j+1:]
    return (cell[:row] + ((lower, up2),) + cell[row+1:],
            cell[:row] + ((lo2, upper),) + cell[row+1:])


def certify(problem, tolerance, seed=None, max_boxes=None):
    """Return the incumbent, lower and upper scores, and number of split boxes."""
    k = problem.k
    cell = (((F(0),)*k, (F(1),)*k),)*problem.row_count
    best = seed if seed is not None else ((F(1, k),)*k,)*problem.row_count
    lower = problem.likelihood(best)
    threshold = (1+F(tolerance))**problem.total
    pending = []
    order = count()
    splits = 0

    def submit(box):
        nonlocal lower, best
        result = problem.relaxation(box)
        if result is not None:
            rows, score, upper = result
            if score > lower:
                best, lower = rows, score
            if upper > lower:
                heappush(pending, (-upper, next(order), box))

    submit(cell)
    while pending and -pending[0][0] > lower*threshold:
        if max_boxes is not None and splits >= max_boxes:
            break
        _, _, box = heappop(pending)
        for part in bisect(box):
            submit(part)
        splits += 1
    upper = max(lower, -pending[0][0]) if pending else lower
    return best, lower, upper, splits
