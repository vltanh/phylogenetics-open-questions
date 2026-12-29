"""Encode mutation observations in a path-set graph-realization problem."""
from dataclasses import dataclass
from itertools import chain
import re


@dataclass(frozen=True)
class Instance:
    event_count: int
    sample_count: int
    observations: tuple

    def __post_init__(self):
        if self.event_count < 0 or self.sample_count <= 0:
            raise ValueError("Require at least one sample and a nonnegative event count")
        normalized = []
        for left, right, events in self.observations:
            events = frozenset(events)
            if not (0 <= left < self.sample_count and 0 <= right < self.sample_count):
                raise ValueError("Unknown sample")
            if any(not 0 <= e < self.event_count for e in events):
                raise ValueError("Unknown event")
            if left == right and events:
                raise ValueError("A self-observation must be empty")
            normalized.append((left, right, events))
        object.__setattr__(self, "observations", tuple(normalized))

    @property
    def edge_count(self):
        return self.event_count + 2 * self.sample_count

    def arms(self, sample):
        first = self.event_count + 2 * sample
        return first, first + 1

    def columns(self):
        columns = [frozenset(self.arms(i)) for i in range(self.sample_count)]
        for left, right, events in self.observations:
            if left != right:
                a, b = self.arms(left)
                c, d = self.arms(right)
                columns.extend(events | {u, v} for u, v in ((a, c), (b, c), (a, d)))
        return tuple(columns)

    def ohto_input(self):
        """Sparse format from Ohto's GRP README (one-based edge IDs)."""
        lines = [str(self.edge_count)]
        lines.extend(" ".join(str(e + 1) for e in col) for col in self.columns())
        return "\n".join(lines) + "\n"


@dataclass(frozen=True)
class Phylogeny:
    # Index of each edge is its event label.
    edges: tuple
    locations: tuple


def components(vertices, edges):
    adjacent = {v: [] for v in vertices}
    for u, v in edges:
        adjacent[u].append(v)
        adjacent[v].append(u)
    membership = {}
    part_count = 0
    for start in adjacent:
        if start not in membership:
            membership[start] = part_count
            stack = [start]
            while stack:
                u = stack.pop()
                for v in adjacent[u]:
                    if v not in membership:
                        membership[v] = part_count
                        stack.append(v)
            part_count += 1
    return membership, part_count


def path_ends(pairs):
    """Return the two endpoints if a nonempty selection is a simple path."""
    degree = {}
    pairs = tuple(pairs)
    for u, v in pairs:
        degree[u] = degree.get(u, 0) + 1
        degree[v] = degree.get(v, 0) + 1
    ends = tuple(u for u, d in degree.items() if d == 1)
    if len(ends) != 2 or any(d > 2 for d in degree.values()):
        return None
    if components(degree, pairs)[1] != 1:
        return None
    return ends


def decode(instance, realized_edges):
    """Check a realization certificate and contract the two marker edges per sample."""
    realized_edges = tuple(tuple(e) for e in realized_edges)
    if len(realized_edges) != instance.edge_count:
        raise ValueError("The realization must specify one edge for every input row")
    vertices = set(chain.from_iterable(realized_edges))
    if any(len(e) != 2 or e[0] == e[1] for e in realized_edges):
        raise ValueError("A tree edge must have two distinct endpoints")
    if len(vertices) != len(realized_edges) + 1 or components(vertices, realized_edges)[1] != 1:
        raise ValueError("The specified edges must form a tree")
    for column in instance.columns():
        if path_ends(realized_edges[e] for e in column) is None:
            raise ValueError("A required column is not a path")
    centers = []
    for i in range(instance.sample_count):
        a, b = instance.arms(i)
        centers.append(next(iter(set(realized_edges[a]) & set(realized_edges[b]))))
    contracted, _ = components(vertices, realized_edges[instance.event_count:])
    event_edges = tuple((contracted[u], contracted[v])
                        for u, v in realized_edges[:instance.event_count])
    return Phylogeny(event_edges, tuple(contracted[v] for v in centers))


def read_ohto(instance, output):
    """Read basis edges from Ohto's output and join disjoint tree components."""
    lines = output.strip().splitlines()
    if lines and lines[0].strip() in {"NonGraphic", "NonGraphic."}:
        return None
    if not lines or not lines[0].startswith("Graphic."):
        raise ValueError("Unrecognized GRP output")
    basis = {}
    for line in lines[1:]:
        match = re.fullmatch(r"\s*(\d+):\s*\((\d+),\s*(\d+)\)\s*", line)
        if match is None:
            raise ValueError("Malformed GRP edge record")
        edge_id, left, right = (int(x) for x in match.groups())
        edge_id -= 1
        if 0 <= edge_id < instance.edge_count:
            if edge_id in basis:
                raise ValueError("Repeated GRP basis edge")
            basis[edge_id] = left, right
    required = set().union(*instance.columns())
    if not required.issubset(basis):
        raise ValueError("GRP omitted a basis edge used in a path")
    vertices = set(chain.from_iterable(basis.values()))
    parts, count = components(vertices, basis.values())
    if len(vertices) != len(basis) + count:
        raise ValueError("GRP basis edges must form a forest")

    glue = {}
    ids = {}
    for v, part in parts.items():
        if part not in glue:
            glue[part] = v
            ids[v] = 0
        else:
            ids[v] = len(ids) - len(glue) + 1
    edges = []
    fresh = len(ids) - len(glue) + 1
    for edge_id in range(instance.edge_count):
        if edge_id in basis:
            u, v = basis[edge_id]
            edges.append((ids[u], ids[v]))
        else:
            edges.append((0, fresh))
            fresh += 1
    return decode(instance, edges)
