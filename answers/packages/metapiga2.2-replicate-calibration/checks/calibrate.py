"""Exact checkpoint tests, interval brackets, and five-taxon split feasibility."""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations
from math import comb

FIVE_SPLITS = tuple(combinations(range(1, 6), 2))
FIVE_EDGES = tuple(
    (i, j) for i, j in combinations(range(len(FIVE_SPLITS)), 2)
    if not set(FIVE_SPLITS[i]) & set(FIVE_SPLITS[j])
)


def accepted(n, successes, p, alpha):
    """Whether p belongs to the uniform-beta confidence set."""
    if not 0 <= successes <= n or not 0 <= p <= 1 or not 0 < alpha < 1:
        raise ValueError("Provide a valid Bernoulli count, probability and error allocation")
    return (n + 1) * comb(n, successes) * p ** successes * (
        1 - p
    ) ** (n - successes) > alpha


def interval_bracket(n, successes, alpha, width=Q(1, 10_000)):
    """Return a closed rational outer bracket for the confidence set."""
    if n < 1 or width <= 0:
        raise ValueError("Provide a positive sample size and bracket width")
    peak = Q(successes, n)

    def outside_bound(outside, inside):
        if accepted(n, successes, outside, alpha):
            return outside
        while abs(outside - inside) > width:
            middle = (outside + inside) / 2
            if accepted(n, successes, middle, alpha):
                inside = middle
            else:
                outside = middle
        return outside

    return outside_bound(Q(0), peak), outside_bound(Q(1), peak)


def five_taxon_law(marginals):
    """Realize the ten five-taxon split marginals, or return None if infeasible."""
    count = len(FIVE_SPLITS)
    if len(marginals) != count:
        raise ValueError("Provide one marginal per lexicographic cherry pair")
    m = tuple(map(Q, marginals))
    if min(m) < 0 or sum(m) != 2:
        return None

    source, sink = 2 * count, 2 * count + 1
    residual = [[Q(0) for _ in range(sink + 1)] for _ in range(sink + 1)]
    for i, mass in enumerate(m):
        residual[source][i] = mass
        residual[count + i][sink] = mass
    for i, j in FIVE_EDGES:
        residual[i][count + j] = Q(2)
        residual[j][count + i] = Q(2)

    flow = Q(0)
    while flow < 2:
        previous = {source: source}
        queue = deque([source])
        while queue and sink not in previous:
            u = queue.popleft()
            for v, capacity in enumerate(residual[u]):
                if v not in previous and capacity > 0:
                    previous[v] = u
                    queue.append(v)
        if sink not in previous:
            return None
        route = []
        v = sink
        while v != source:
            u = previous[v]
            route.append((u, v))
            v = u
        amount = min(residual[u][v] for u, v in route)
        for u, v in route:
            residual[u][v] -= amount
            residual[v][u] += amount
        flow += amount
    return {
        (FIVE_SPLITS[i], FIVE_SPLITS[j]):
        (residual[count + j][i] + residual[count + i][j]) / 2
        for i, j in FIVE_EDGES
    }
