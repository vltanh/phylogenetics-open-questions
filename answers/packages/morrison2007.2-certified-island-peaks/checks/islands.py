"""Audit a seeded superlevel component using exact interval scores."""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class IslandAudit:
    certain: frozenset
    possible: frozenset
    peak_interval: tuple
    candidate: object
    worst_ratio: Fraction
    dry_boundary: frozenset


def audit_island(seed, neighbors, interval, water):
    """Return sharp bounds for independent intervals at a certified wet seed."""
    if water <= 0:
        raise ValueError("water level must be positive")
    bounds = {}

    def bound(vertex):
        if vertex not in bounds:
            lower, upper = map(Fraction, interval(vertex))
            if not 0 <= lower <= upper:
                raise ValueError("expected nonnegative ordered score bounds")
            bounds[vertex] = lower, upper
        return bounds[vertex]

    if bound(seed)[0] < water:
        raise ValueError("seed is not certified above the water level")
    possible = {seed}
    dry = set()
    adjacency = {}
    queue = deque([seed])
    while queue:
        current = queue.popleft()
        edges = tuple(neighbors(current))
        adjacency[current] = edges
        for vertex in edges:
            if vertex not in possible and vertex not in dry:
                if bound(vertex)[1] >= water:
                    possible.add(vertex)
                    queue.append(vertex)
                else:
                    dry.add(vertex)
    certain = {seed}
    queue.append(seed)
    while queue:
        for vertex in adjacency[queue.popleft()]:
            if vertex not in certain and bound(vertex)[0] >= water:
                certain.add(vertex)
                queue.append(vertex)

    # The largest other upper endpoint is the first or second in this list.
    top = sorted(possible, key=lambda vertex: bound(vertex)[1], reverse=True)[:2]
    highest = top[0]
    second = bound(top[1])[1] if len(top) == 2 else 0

    def loss(vertex):
        other_upper = second if vertex == highest else bound(highest)[1]
        return max(Fraction(1), other_upper / bound(vertex)[0])

    candidate = min(certain, key=loss)
    peak = max(bound(vertex)[0] for vertex in certain), bound(highest)[1]
    return IslandAudit(frozenset(certain), frozenset(possible), peak, candidate,
                       loss(candidate), frozenset(dry))
