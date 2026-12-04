"""Exact superlevel reachability for products of finite undirected score graphs."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from math import lcm


@dataclass(frozen=True)
class Factor:
    scores: tuple[Fraction, ...]
    neighbors: tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class Closure:
    path: tuple[tuple[int, ...], ...]
    components: tuple[frozenset[int], ...]
    maximum: tuple[Fraction, ...]


def score(factors, state):
    return sum(factor.scores[v] for factor, v in zip(factors, state, strict=True))


def component(factor, start, floor):
    """Return BFS predecessor pointers in the inclusive superlevel component."""
    previous = {start: None}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in factor.neighbors[u]:
            if v not in previous and factor.scores[v] >= floor:
                previous[v] = u
                queue.append(v)
    return previous


def trace(previous, end):
    path = []
    while end is not None:
        path.append(end)
        end = previous[end]
    return reversed(path)


def climb(factors, start, floor):
    """Return the reachable max-score tuple with its component certificate and witness."""
    state = list(start)
    total = score(factors, state)
    if total < floor:
        raise ValueError("Starting tuple is below the floor.")
    path = [tuple(state)]
    while True:
        improved = False
        maps = []
        for i, factor in enumerate(factors):
            initial = state[i]
            base = total - factor.scores[initial]
            previous = component(factor, initial, floor - base)
            maps.append(previous)
            best = max(previous, key=factor.scores.__getitem__)
            if factor.scores[best] > factor.scores[initial]:
                for step in trace(previous, best):
                    if step != initial:
                        state[i] = step
                        path.append(tuple(state))
                total = base + factor.scores[best]
                improved = True
        if not improved:
            break
    maxima = tuple(factor.scores[v] for factor, v in zip(factors, state, strict=True))
    return Closure(tuple(path), tuple(frozenset(p) for p in maps), maxima)


def floor_path(factors, start, target, floor):
    """Return a path above the inclusive floor, or None if no such path exists."""
    if min(score(factors, start), score(factors, target)) < floor:
        return None
    left = climb(factors, start, floor)
    right = climb(factors, target, floor)
    x, y = left.path[-1], right.path[-1]
    if left.maximum != right.maximum:
        return None
    if any(v not in members for v, members in zip(y, left.components, strict=True)):
        return None

    state = list(x)
    total = sum(left.maximum)
    result = list(left.path)
    for i, factor in enumerate(factors):
        if x[i] == y[i]:
            continue
        previous = component(factor, x[i], floor - total + factor.scores[x[i]])
        for step in trace(previous, y[i]):
            if step != x[i]:
                state[i] = step
                result.append(tuple(state))
    result.extend(reversed(right.path[:-1]))
    return tuple(result)


def highest_floor(factors, start, target):
    """Return (greatest feasible score floor, path), or None for disconnected states."""
    floor_min = sum(min(factor.scores) for factor in factors)
    floor_max = min(score(factors, start), score(factors, target))
    if floor_path(factors, start, target, floor_min) is None:
        return None
    scale = lcm(*(Fraction(weight).denominator for factor in factors for weight in factor.scores))
    low, high = int(scale * floor_min), int(scale * floor_max)
    while low < high:
        candidate = (low + high + 1) // 2
        if floor_path(factors, start, target, Fraction(candidate, scale)) is not None:
            low = candidate
        else:
            high = candidate - 1
    optimum = Fraction(low, scale)
    return optimum, floor_path(factors, start, target, optimum)
