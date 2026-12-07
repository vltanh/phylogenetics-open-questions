"""Cartesian product reduction for regular NT-st-orientation."""

from collections import deque
from dataclasses import dataclass


@dataclass(frozen=True)
class Graph:
    order: int
    edges: tuple

    def __post_init__(self):
        if self.order < 1:
            raise ValueError("graph must be nonempty")
        edges = tuple(tuple(sorted(edge)) for edge in self.edges)
        if any(not 0 <= u < v < self.order for u, v in edges):
            raise ValueError("edges must join two distinct valid vertices")
        if len(set(edges)) != len(edges):
            raise ValueError("graph must be simple")
        object.__setattr__(self, "edges", edges)

    def degrees(self):
        counts = [0] * self.order
        for u, v in self.edges:
            counts[u] += 1
            counts[v] += 1
        return tuple(counts)


def cartesian(left, right):
    """Graph product on indices (g, h) encoded as g * right.order + h."""
    width = right.order
    horizontal = [(u*width+h, v*width+h)
                  for u, v in left.edges for h in range(width)]
    vertical = [(g*width+u, g*width+v)
                for g in range(left.order) for u, v in right.edges]
    return Graph(left.order * width, tuple(horizontal + vertical))


def lift(left, right, arcs_left, arcs_right):
    """Form the factorwise product orientation."""
    width = right.order
    return frozenset(
        [(u*width+h, v*width+h) for u, v in arcs_left for h in range(width)]
        + [(g*width+u, g*width+v) for g in range(left.order) for u, v in arcs_right]
    )


def restrict(left, right, oriented):
    """Read orientations in the two zero-coordinate reference fibers."""
    width = right.order
    arcs_left = frozenset((u//width, v//width) for u, v in oriented if u%width == v%width == 0)
    arcs_right = frozenset((u,v) for u,v in oriented if u < width and v < width)
    if lift(left,right,arcs_left,arcs_right) != oriented:
        raise ValueError("orientation is not factorwise")
    return arcs_left, arcs_right


def degree_factor(degree):
    """Return the regular factor, its orientation and designated terminals."""
    if degree < 1:
        raise ValueError("positive degree increase required")
    if degree == 1:
        edge = ((0,1),)
        return Graph(2,edge), frozenset(edge), 0, 1
    part = degree + 1
    edges = tuple((a,part+b) for a in range(part) for b in range(part) if a != b)
    ranks = [0] + [2]*(part-1) + [3] + [1]*(part-1)
    arcs = frozenset((u,v) if ranks[u] < ranks[v] else (v,u) for u,v in edges)
    return Graph(2*part,edges), arcs, 0, part


def regular_instance(base, source, sink, target_degree):
    """Reduce a designated cubic instance to a target degree of at least four."""
    if (not (0 <= source < base.order and 0 <= sink < base.order)
            or any(degree != 3 for degree in base.degrees())):
        raise ValueError("expected a cubic graph with valid designated terminals")
    factor, _, low, high = degree_factor(target_degree-3)
    return (cartesian(base,factor), source*factor.order+low,
            sink*factor.order+high)


def verify_nt_st(graph, arcs, source, sink):
    """Check the certificate using topological sorting and arc-deletion reachability."""
    if len(arcs) != len(graph.edges) or {
            tuple(sorted(edge)) for edge in arcs} != set(graph.edges):
        return False
    forward = [[] for _ in range(graph.order)]
    indegrees = [0] * graph.order
    for u,v in arcs:
        forward[u].append(v)
        indegrees[v] += 1
    if [u for u,degree in enumerate(indegrees) if degree==0] != [source]:
        return False
    if [u for u,next_vertices in enumerate(forward) if not next_vertices] != [sink]:
        return False
    queue = deque([source])
    visited = 0
    while queue:
        u = queue.popleft()
        visited += 1
        for v in forward[u]:
            indegrees[v] -= 1
            if indegrees[v] == 0:
                queue.append(v)
    if visited != graph.order:
        return False

    for u,v in arcs:
        todo = [other for other in forward[u] if other != v]
        seen = set(todo)
        while todo:
            current = todo.pop()
            if current == v:
                return False
            for nxt in forward[current]:
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
    return True
