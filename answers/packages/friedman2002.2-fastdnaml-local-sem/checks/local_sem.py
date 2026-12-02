"""Exact F84 posterior counts and certified local SEM for a rational power grid."""

from collections import defaultdict, deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

STATES = range(4)
CELLS = tuple(product(STATES, repeat=2))
GROUP = (0, 1, 0, 1)  # A, C, G, T
ZMIN = Q(1, 10**15)
ZMAX = 1 - Q(1, 10**6)


def pair(x, y):
    return (x, y) if x < y else (y, x)


def adjacency(edges):
    graph = defaultdict(list)
    for x, y in edges:
        graph[x].append(y)
        graph[y].append(x)
    return graph


def transpose(table):
    return tuple(tuple(table[y][x] for y in STATES) for x in STATES)


def compose(joint, cond):
    return tuple(tuple(sum(joint[a][b] * cond[b][c] for b in STATES)
                       for c in STATES) for a in STATES)


@lru_cache(maxsize=None)
def kernel(pi, power, rate, y):
    """Exact native kernel for q=1/power, integer rate, and z=y**power."""
    q_power, rate_power = y**rate, y**(rate * power)
    group_mass = tuple(sum(pi[b] for b in STATES if GROUP[b] == GROUP[a])
                       for a in STATES)
    return tuple(tuple(
        (1 - q_power) * pi[b]
        + (q_power - rate_power) * (pi[b] / group_mass[a] if GROUP[a] == GROUP[b] else 0)
        + rate_power * (a == b)
        for b in STATES) for a in STATES)


def pattern_posteriors(tree, graph, masks, rate, pi, power):
    """Return pattern likelihood and both directions of every edge joint table."""
    matrices = {edge: kernel(pi, power, rate, y) for edge, y in tree.items()}

    @lru_cache(maxsize=None)
    def cavity(at, excluded):
        incoming = []
        for neighbor in graph[at]:
            if neighbor == excluded:
                continue
            child = cavity(neighbor, at)
            mat = matrices[pair(at, neighbor)]
            incoming.append(tuple(sum(mat[a][b] * child[b] for b in STATES)
                                  for a in STATES))
        return tuple((a in masks.get(at, STATES)) * prod(v[a] for v in incoming)
                     for a in STATES)

    directed = {}
    likelihood = None
    for x, y in tree:
        u, v = cavity(x, y), cavity(y, x)
        mat = matrices[(x, y)]
        joint = tuple(tuple(pi[a] * u[a] * mat[a][b] * v[b] for b in STATES)
                      for a in STATES)
        if likelihood is None:
            likelihood = sum(joint[a][b] for a, b in CELLS)
        scaled = tuple(tuple(z / likelihood for z in row) for row in joint)
        directed[x, y] = scaled
        directed[y, x] = transpose(scaled)
    return likelihood, directed


def moves(tree, minimum, radius):
    """Source's geometry before its traversal-order and duplicate restrictions."""
    if radius < 1 or minimum > radius:
        return
    graph = adjacency(tree)

    def visit(at, previous, remaining, distance):
        for other in graph[at]:
            if other != previous:
                if distance >= minimum:
                    yield pair(at, other)
                if remaining > 1:
                    yield from visit(other, at, remaining - 1, distance + 1)

    for p in sorted(graph):
        if len(graph[p]) != 3:
            continue
        for u in sorted(graph[p]):
            a, b = sorted(v for v in graph[p] if v != u)
            for start in (a, b):
                for c, d in visit(start, p, radius, 1):
                    yield (p, u, a, b, c, d)


def terms(move):
    p, u, a, b, c, d = move
    removed = (pair(p, a), pair(p, b), pair(c, d), pair(p, u))
    added = (pair(a, b), pair(p, c), pair(p, d), pair(p, u))
    return removed, added


def counts(tree, patterns, records, pi, power):
    graph = adjacency(tree)
    grafts = defaultdict(set)
    wanted = set()
    for move in records:
        p, u, a, b, c, d = move
        grafts[p, u, a, b].update((c, d))
        for term_list in terms(move):
            wanted.update(term_list)

    # Each listed graft endpoint lies on a retained branch whose path to p
    # follows at most the caller's radius. Stop the breadth-first search once
    # all endpoints have been found, preserving the neighborhood bound.
    paths = {}
    for p, u, a, b in grafts:
        reached = grafts[p, u, a, b].copy()
        schedule = []
        pending = deque(((a, p), (b, p)))
        while pending and reached:
            x, previous = pending.popleft()
            reached.discard(x)
            schedule.append((previous, x))
            pending.extend((v, x) for v in graph[x] if v != previous)
        if reached:
            raise ValueError("graft edge outside the retained component")
        paths[p, u, a, b] = schedule

    totals = defaultdict(lambda: [Q(0)] * len(CELLS))
    for masks, rate, weight in patterns:
        if not weight:
            continue
        _, joints = pattern_posteriors(tree, graph, masks, rate, pi, power)
        cond = {}
        for edge, joint in joints.items():
            normalized = []
            for row in joint:
                mass = sum(row)
                normalized.append(tuple(z / mass for z in row) if mass else (Q(1, 4),) * 4)
            cond[edge] = tuple(normalized)

        found = {edge: joints[edge] for edge in wanted if edge in joints}
        for (p, _, a, b), schedule in paths.items():
            join = compose(joints[a, p], cond[p, b])
            found[pair(a, b)] = join if a < b else transpose(join)
            j_from_p = {a: joints[p, a], b: joints[p, b]}
            for x, y in schedule:
                if x != p:
                    j_from_p[y] = compose(j_from_p[x], cond[x, y])
                key = pair(p, y)
                if key in wanted:
                    found[key] = j_from_p[y] if p < y else transpose(j_from_p[y])

        assert set(found) == wanted
        for edge, joint in found.items():
            total = totals[rate, edge]
            for index, (a, b) in enumerate(CELLS):
                total[index] += weight * joint[a][b]
    return totals


@lru_cache(maxsize=None)
def log_unit_bounds(x, order):
    """Bounds for log(x) on [1,2], using the atanh series with a geometric tail."""
    u = (x - 1) / (x + 1)
    lo = 2 * sum(u**(2 * j + 1) / (2 * j + 1) for j in range(order))
    tail = 2 * u**(2 * order + 1) / ((2 * order + 1) * (1 - u * u))
    return lo, lo + tail


@lru_cache(maxsize=None)
def log_bounds(x, order):
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = log_unit_bounds(x, order)
    log_two_lo, log_two_hi = log_unit_bounds(Q(2), order)
    base = (k * log_two_lo, k * log_two_hi)
    return lo + min(base), hi + max(base)


def certified_step(tree, patterns, pi, power, grid, records, order=12):
    """Return a certified update and interval for the best finite-grid surrogate."""
    grid = tuple(grid)
    assert power >= 1 and grid
    assert all(y > 0 and ZMIN <= y**power <= ZMAX
               for y in (*tree.values(), *grid))
    records = tuple(records)
    totals = counts(tree, patterns, records, pi, power)
    rates = {rate for _, rate, weight in patterns if weight}

    @lru_cache(maxsize=None)
    def edge_score(edge, y):
        lo = hi = Q(0)
        for rate in rates:
            mat = kernel(pi, power, rate, y)
            for index, (a, b) in enumerate(CELLS):
                weight = totals[rate, edge][index]
                if weight:
                    first, second = log_bounds(mat[a][b] / pi[b], order)
                    lo += weight * first
                    hi += weight * second
        return lo, hi

    best = tree
    best_lo = best_hi = Q(0)
    for move in records:
        removed, added = terms(move)
        previous = [edge_score(edge, tree[edge]) for edge in removed]
        options = [[(edge_score(edge, y), y) for y in grid] for edge in added]
        picked = [max(choices, key=lambda item: item[0][0]) for choices in options]
        lo = sum(bounds[0] for bounds, _ in picked) - sum(hi for _, hi in previous)
        hi = sum(max(bounds[1] for bounds, _ in choices) for choices in options)
        hi -= sum(lo for lo, _ in previous)
        best_hi = max(best_hi, hi)
        if lo > best_lo:
            best_lo = lo
            best = {edge: y for edge, y in tree.items() if edge not in removed}
            best.update({edge: y for edge, (_, y) in zip(added, picked)})
    return best, (best_lo, best_hi)
