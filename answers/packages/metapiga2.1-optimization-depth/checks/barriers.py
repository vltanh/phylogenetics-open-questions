"""Path and cut certificates for finite topology score tables."""

from collections import deque
from heapq import heappop, heappush
from itertools import count


def widest(graph, score, start, goals):
    """Return the largest minimum score after leaving start and a witness path."""
    if start in goals:
        raise ValueError("The start must be distinct from every goal")
    sequence = count()
    parents = {}
    reached = {start}
    pending = []
    for vertex in graph[start]:
        heappush(pending, (-score[vertex], next(sequence), start, vertex))
    while pending:
        negative, _, parent, vertex = heappop(pending)
        if vertex in reached:
            continue
        capacity = -negative
        reached.add(vertex)
        parents[vertex] = parent
        if vertex in goals:
            path = [vertex]
            while path[-1] != start:
                path.append(parents[path[-1]])
            return capacity, tuple(reversed(path))
        for neighbor in graph[vertex]:
            if neighbor not in reached:
                heappush(pending, (-min(capacity, score[neighbor]), next(sequence), vertex, neighbor))
    return None, ()


def depth_interval(graph, lower, upper, start, goals):
    if any(lower[v] > upper[v] for v in graph):
        raise ValueError("Every score interval must be ordered")
    lower_height, _ = widest(graph, lower, start, goals)
    upper_height, _ = widest(graph, upper, start, goals)
    if lower_height is None or upper_height is None:
        raise ValueError("At least one goal must be reachable")
    return max(0, lower[start] - upper_height), max(0, upper[start] - lower_height)


def active_path(graph, scores, start, goals, height):
    """Reachability at a given threshold, including the starting vertex."""
    if scores[start] < height:
        return (), frozenset()
    parents = {start: None}
    waiting = deque([start])
    while waiting:
        vertex = waiting.popleft()
        if vertex in goals:
            path = [vertex]
            while path[-1] != start:
                path.append(parents[path[-1]])
            return tuple(reversed(path)), frozenset(parents)
        for neighbor in graph[vertex]:
            if neighbor not in parents and scores[neighbor] >= height:
                parents[neighbor] = vertex
                waiting.append(neighbor)
    return (), frozenset(parents)


def threshold_certificate(graph, lower, upper, start, goals, height):
    path, _ = active_path(graph, lower, start, goals, height)
    if path:
        return "path", path
    optimistic, reached = active_path(graph, upper, start, goals, height)
    if not optimistic:
        return "cut", reached
    return "undetermined", optimistic
