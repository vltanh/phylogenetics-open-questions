"""Exact whole-core-column rewards and local realignment on a finite DAG."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

GAP = None


def window_graph(baseline, free_rows, row_count):
    """Keep the projected fixed profile. A free row emits its residues in order."""
    if row_count < 0:
        raise ValueError("Row count must be nonnegative")
    active = tuple(free_rows)
    if len(set(active)) != len(active) or any(not 0 <= i < row_count for i in active):
        raise ValueError("Free row indices must be distinct and in range")
    if any(len(col) != row_count or all(x is GAP for x in col) for col in baseline):
        raise ValueError("Each input column must have the declared height and a residue")
    words = [tuple(col[i] for col in baseline if col[i] is not GAP) for i in range(row_count)]
    if any(tuple(sorted(set(word))) != word for word in words):
        raise ValueError("Residue positions must be strictly increasing in every row")
    free = set(active)
    fixed = [tuple(GAP if i in free else x for i, x in enumerate(col)) for col in baseline]
    fixed = [col for col in fixed if any(x is not GAP for x in col)]
    tracks = [fixed] + [words[i] for i in active]
    limits = tuple(map(len, tracks))
    prefixes = tuple(product(*(range(n + 1) for n in limits)))
    indices = {state: i for i, state in enumerate(prefixes)}
    graph = [[] for _ in prefixes]
    for state in prefixes:
        ready = [i for i, (j, n) in enumerate(zip(state, limits)) if j < n]
        for size in range(1, len(ready) + 1):
            for selected in combinations(ready, size):
                col = list(fixed[state[0]]) if 0 in selected else [GAP] * row_count
                for row in selected:
                    if row != 0:
                        col[active[row - 1]] = tracks[row][state[row]]
                target = tuple(j + (i in selected) for i, j in enumerate(state))
                graph[indices[state]].append((indices[target], tuple(col)))
    return graph


def same_structure_factor(column, predictions, prior):
    """Likelihood ratio for a shared type against independent type draws."""
    evidence = [predictions[i, x] for i, x in enumerate(column) if x is not GAP]
    base = tuple(map(Fraction, prior))
    if not evidence or any(p <= 0 for p in base) or sum(base) != 1:
        raise ValueError("Use nonempty columns and a strictly positive probability prior")
    if any(len(p) != len(base) or any(x < 0 for x in p) or sum(p) != 1 for p in evidence):
        raise ValueError("Each prediction must be a probability vector over the prior types")
    return sum(prob * prod(Fraction(p[j]) / prob for p in evidence)
               for j, prob in enumerate(base))


def posterior_rewards(graph, outside_cores=0, *, normalized=True):
    """Give each column its posterior reward. Edges are (v, column, unmarked, marked)."""
    if not graph or outside_cores < 0:
        raise ValueError("Use a graph with a start vertex and a nonnegative outside count")
    for i, edges in enumerate(graph):
        if any(not i < j < len(graph) or w0 < 0 or w1 < 0 for j, _, w0, w1 in edges):
            raise ValueError("Graph order must be topological and edge weights nonnegative")
    bound = [0] * len(graph)
    for u, edges in enumerate(graph):
        for v, _, _, w1 in edges:
            bound[v] = max(bound[v], bound[u] + (w1 > 0))
    # Terminating paths may have at most L marked edges.
    L = bound[-1]
    zero = Fraction(0)
    forward = [[zero] * (L + 1) for _ in graph]
    backward = [[zero] * (L + 1) for _ in graph]
    forward[0][0] = Fraction(1)
    for u, edges in enumerate(graph):
        for v, _, w0, w1 in edges:
            for k, mass in enumerate(forward[u]):
                forward[v][k] += mass * w0
                if k < L:
                    forward[v][k + 1] += mass * w1
    Z = sum(forward[-1])
    if not Z:
        raise ValueError("At least one positive-weight reference path is required")
    for k in range(L + 1):
        denom = outside_cores + k
        backward[-1][k] = (Fraction(1, denom) if denom else zero) if normalized else Fraction(1)
    total = defaultdict(Fraction)
    for u in reversed(range(len(graph) - 1)):
        for v, col, w0, w1 in graph[u]:
            for k in range(L + 1):
                backward[u][k] += w0 * backward[v][k]
                if k < L and w1:
                    marked = w1 * backward[v][k + 1]
                    backward[u][k] += marked
                    total[col] += forward[u][k] * marked
    return {c: value / Z for c, value in total.items() if value}


def best_path(graph, rewards):
    """Return a longest candidate path with scores given by exact column IDs."""
    if not graph:
        raise ValueError("Candidate graph requires a start vertex")
    values, back = {0: Fraction(0)}, {}
    for u, edges in enumerate(graph):
        if u not in values:
            continue
        for v, col in edges:
            if not u < v < len(graph):
                raise ValueError("Candidate graph order must be topological")
            score = values[u] + rewards.get(col, 0)
            if v not in values or score > values[v]:
                values[v] = score
                back[v] = u, col
    v = len(graph) - 1
    if v not in values:
        raise ValueError("Candidate graph requires a start-to-finish path")
    optimum = values[v]
    cols = []
    while v:
        v, col = back[v]
        cols.append(col)
    return tuple(reversed(cols)), optimum


def robust_realign(graph, baseline, lower, upper):
    """Maximize a lower bound on gain. Omitted endpoints are zero.

    The baseline must be a feasible path in the supplied graph.
    """
    base_set = set(baseline)
    for col in base_set | lower.keys() | upper.keys():
        if not 0 <= lower.get(col, 0) <= upper.get(col, 0) <= 1:
            raise ValueError("Rewards must lie in valid subintervals of [0, 1]")
    reward = dict(lower)
    reward.update({col: upper.get(col, 0) for col in base_set})
    alternative, score = best_path(graph, reward)
    guaranteed = score - sum(reward[col] for col in baseline)
    if guaranteed <= 0:
        return tuple(baseline), Fraction(0)
    return alternative, guaranteed
