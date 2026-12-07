"""Exact parametric near-optimal paths and their validity regions."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from json import dumps, loads
from pathlib import Path


def affine_at(form, point):
    return form[0] + sum(a * b for a, b in zip(form[1:], point, strict=True))


def plus(left, right):
    return tuple(a + b for a, b in zip(left, right, strict=True))


def minus(left, right):
    return tuple(a - b for a, b in zip(left, right, strict=True))


def scale(factor, form):
    return tuple(factor * a for a in form)


def intersection(facets):
    """Intersection of the selected hyperplanes, if uniquely defined."""
    rows = [[*map(Fraction, facet[1:]), -Fraction(facet[0])] for facet in facets]
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        divisor = rows[i][i]
        rows[i] = [value / divisor for value in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i], strict=True)]
    return tuple(row[-1] for row in rows)


def vertices(domain, dimension):
    """Vertices of a bounded rational intersection of affine halfspaces."""
    rows = tuple(dict.fromkeys(domain))
    result = set()
    if any(len(row) != dimension + 1 for row in rows):
        raise ValueError("Every inequality needs a constant and one coefficient per parameter")
    for facets in combinations(rows, dimension):
        point = intersection(facets)
        if point is not None and all(affine_at(r, point) <= 0 for r in rows):
            result.add(point)
    return tuple(sorted(result))


def box(bounds):
    dimension = len(bounds)
    rows = []
    for axis, (lower, upper) in enumerate(bounds):
        positive, negative = [0] * dimension, [0] * dimension
        positive[axis], negative[axis] = 1, -1
        rows.extend(((-upper, *positive), (lower, *negative)))
    return tuple(rows)


@dataclass(frozen=True)
class Edge:
    target: int
    cost: tuple
    label: tuple | None = None
    move: int | None = None


class Graph:
    def __init__(self, edges, source=0, sink=None, dimension=None):
        self.edges = tuple(tuple(dict.fromkeys(outgoing)) for outgoing in edges)
        self.source = source
        self.sink = len(self.edges) - 1 if sink is None else sink
        first = next((len(e.cost) - 1 for row in self.edges for e in row), None)
        self.dimension = first if dimension is None else dimension
        if self.dimension is None or self.dimension < 0:
            raise ValueError("Supply a dimension for an edgeless graph")
        self.zero = (0,) * (self.dimension + 1)
        if not 0 <= source <= self.sink < len(self.edges):
            raise ValueError("Invalid source or sink")
        if self.edges[self.sink] or any(
            not i < e.target < len(self.edges) or len(e.cost) != self.dimension + 1
            for i, row in enumerate(self.edges) for e in row
        ):
            raise ValueError("Edges must respect topological index order and the sink has no outgoing edges")

    def suffix(self, point, forced_exclusion=None, edge_costs=None):
        dist = [None] * len(self.edges)
        path_forms = [None] * len(self.edges)
        dist[self.sink], path_forms[self.sink] = Fraction(0), self.zero
        for i in range(len(self.edges) - 1, -1, -1):
            for e in self.edges[i]:
                tail = dist[e.target]
                if tail is None or (forced_exclusion is not None and e.label == forced_exclusion):
                    continue
                step = affine_at(e.cost, point) if edge_costs is None else edge_costs[e]
                cost = step + tail
                if dist[i] is None or cost < dist[i]:
                    dist[i] = cost
                    path_forms[i] = plus(e.cost, path_forms[e.target])
        return dist, path_forms[self.source]

    def prefixes(self, edge_costs):
        dist = [None] * len(self.edges)
        dist[self.source] = Fraction(0)
        for i, row in enumerate(self.edges):
            if dist[i] is None:
                continue
            for e in row:
                cost = dist[i] + edge_costs[e]
                if dist[e.target] is None or cost < dist[e.target]:
                    dist[e.target] = cost
        return dist


def linear_alignment(sequences, match, mismatch, gap, weights=None, substitutions=None):
    dimension = len(gap) - 1
    if dimension < 0 or any(len(form) != dimension + 1 for form in (match, mismatch, gap)):
        raise ValueError("Scoring forms must have compatible dimensions")
    substitutions = {} if substitutions is None else substitutions
    if any(len(form) != dimension + 1 for form in substitutions.values()):
        raise ValueError("Substitution overrides must match the parameter dimension")
    ranges = [range(len(row) + 1) for row in sequences]
    positions = tuple(product(*ranges))
    index = {position: i for i, position in enumerate(positions)}
    row_pairs = tuple(combinations(range(len(sequences)), 2))
    weights = {} if weights is None else weights
    graph = []
    for x in positions:
        row = []
        for move in range(1, 1 << len(sequences)):
            taken = tuple(bool(move & (1 << k)) for k in range(len(sequences)))
            y = tuple(n + t for n, t in zip(x, taken, strict=True))
            if y not in index:
                continue
            column = tuple(n if t else -1 for n, t in zip(x, taken, strict=True))
            score = (0,) * (dimension + 1)
            for i, j in row_pairs:
                if taken[i] and taken[j]:
                    left, right = sequences[i][x[i]], sequences[j][x[j]]
                    cost = substitutions.get(tuple(sorted((left, right))), match if left == right else mismatch)
                elif taken[i] or taken[j]:
                    cost = gap
                else:
                    continue
                score = plus(score, scale(weights.get((i, j), 1), cost))
            row.append(Edge(index[y], score, column, move))
        graph.append(row)
    return Graph(graph, dimension=dimension)


def restrict_departures(graph, reference, count):
    """Keep exactly count nonreference departures from reference vertices."""
    if count < 0:
        raise ValueError("Departure count must be nonnegative")
    vertex = graph.source
    expected = {}
    for move in reference:
        selected = [e for e in graph.edges[vertex] if e.move == move]
        if len(selected) != 1:
            raise ValueError("Invalid reference move")
        expected[vertex] = selected[0]
        vertex = selected[0].target
    if vertex != graph.sink:
        raise ValueError("Reference must consume all rows")
    width = count + 1
    last = len(graph.edges) * width
    rows = []
    for i, edges in enumerate(graph.edges):
        for used in range(width):
            row = []
            for edge in edges:
                added = int(i in expected and edge != expected[i])
                if used + added <= count:
                    row.append(Edge(edge.target * width + used + added, edge.cost, edge.label, edge.move))
            if i == graph.sink and used == count:
                row.append(Edge(last, graph.zero))
            rows.append(row)
    rows.append([])
    return Graph(rows, graph.source * width, last, graph.dimension)


@dataclass(frozen=True)
class Diagram:
    domain: tuple
    forms: tuple
    support: tuple
    oracle_calls: int


def optimum_diagram(graph, domain):
    """Build a lower envelope certified across the entire compact domain."""
    dimension = graph.dimension
    domain = tuple(domain)
    corners = vertices(domain, dimension)
    if not corners:
        raise ValueError("Parameter domain must be nonempty and bounded")
    directions = tuple((0, *form[1:]) for form in domain)
    unit_box = box([(-1, 1)] * dimension)
    if any(any(direction) for direction in vertices((*unit_box, *directions), dimension)):
        raise ValueError("Parameter domain must be bounded")
    cache = {}

    def optimize(point):
        if point not in cache:
            _, form = graph.suffix(point)
            if form is None:
                raise ValueError("The baseline graph has no complete path")
            cache[point] = form
        return cache[point]

    seen = {optimize(corners[0])}
    while True:
        forms = tuple(sorted(seen))
        cell_points = set()
        new = set()
        for candidate in forms:
            cell = (*domain, *(minus(candidate, f) for f in forms if candidate != f))
            for point in vertices(cell, dimension):
                cell_points.add(point)
                other = optimize(point)
                if affine_at(other, point) < affine_at(candidate, point):
                    new.add(other)
        if not new:
            return Diagram(domain, forms, tuple(sorted(cell_points)), len(cache))
        seen.update(new)


def envelope_at(diagram, point):
    return min(affine_at(form, point) for form in diagram.forms)


class NearOptimal:
    def __init__(self, graph, diagram, slack, multiplier=1):
        self.graph = graph
        self.diagram = diagram
        self.slack = tuple(slack)
        if len(self.slack) != graph.dimension + 1 or multiplier < 0:
            raise ValueError("Supply compatible slack and a nonnegative optimum multiplier")
        self.multiplier = multiplier
        self.limit = tuple(multiplier * envelope_at(diagram, p) + affine_at(self.slack, p)
                           for p in diagram.support)
        self.edge_costs = [{edge: affine_at(edge.cost, point) for row in graph.edges for edge in row}
                           for point in diagram.support]
        self.tail = [graph.suffix(point, edge_costs=costs)[0]
                     for point, costs in zip(diagram.support, self.edge_costs, strict=True)]

    def region(self, path_form):
        inequalities = [minus(path_form, plus(scale(self.multiplier, base), self.slack))
                        for base in self.diagram.forms]
        return (*self.diagram.domain, *inequalities)

    def witnesses(self, path_form):
        return [p for p, bound in zip(self.diagram.support, self.limit, strict=True)
                if affine_at(path_form, p) <= bound]

    def paths(self):
        graph = self.graph
        initial = tuple((i, Fraction(0)) for i, value in enumerate(self.limit)
                        if self.tail[i][graph.source] is not None and self.tail[i][graph.source] <= value)
        if not initial:
            return
        pending = [(graph.source, None, graph.zero, initial)]
        while pending:
            node, path, form, feasible = pending.pop()
            if node == graph.sink:
                moves = []
                while path is not None:
                    edge, path = path
                    moves.append(edge)
                yield tuple(reversed(moves)), form
                continue
            for edge in reversed(graph.edges[node]):
                continuation = []
                for i, cost in feasible:
                    tail = self.tail[i][edge.target]
                    if tail is None:
                        continue
                    value = cost + self.edge_costs[i][edge]
                    if value + tail <= self.limit[i]:
                        continuation.append((i, value))
                if continuation:
                    pending.append((edge.target, (edge, path), plus(form, edge.cost), tuple(continuation)))

    def possible_labels(self):
        selected = set()
        for i, costs in enumerate(self.edge_costs):
            front = self.graph.prefixes(costs)
            tail = self.tail[i]
            for node, row in enumerate(self.graph.edges):
                if front[node] is None:
                    continue
                for edge in row:
                    if edge.label is not None and tail[edge.target] is not None:
                        if front[node] + costs[edge] + tail[edge.target] <= self.limit[i]:
                            selected.add(edge.label)
        return selected

    def can_avoid(self, label):
        for point, limit, costs in zip(self.diagram.support, self.limit, self.edge_costs, strict=True):
            dist, _ = self.graph.suffix(point, forced_exclusion=label, edge_costs=costs)
            if dist[self.graph.source] is not None and dist[self.graph.source] <= limit:
                return True
        return False


def encode_rational(value):
    if isinstance(value, Fraction):
        return str(value)
    raise TypeError(type(value).__name__)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--columns", action="store_true", help="Report possible and forced columns without listing paths")
    args = parser.parse_args()
    data = loads(args.instance.read_text())
    forms = {key: tuple(map(Fraction, data[key])) for key in ("match", "mismatch", "gap", "slack")}
    overrides = {tuple(sorted(entry["letters"])): tuple(map(Fraction, entry["form"]))
                 for entry in data.get("substitutions", [])}
    graph = linear_alignment(data["sequences"], forms["match"], forms["mismatch"], forms["gap"],
                             substitutions=overrides)
    region = box([tuple(map(Fraction, pair)) for pair in data["bounds"]])
    region += tuple(tuple(map(Fraction, row)) for row in data.get("inequalities", []))
    diagram = optimum_diagram(graph, region)
    candidates = restrict_departures(graph, data["reference"], data["departures"]) if "departures" in data else graph
    query = NearOptimal(candidates, diagram, forms["slack"], Fraction(data.get("multiplier", 1)))
    output = {"baseline_forms": diagram.forms, "support": diagram.support, "oracle_calls": diagram.oracle_calls}
    if args.columns:
        possible = sorted(query.possible_labels())
        output["possible_columns"] = possible
        output["forced_columns"] = [column for column in possible if not query.can_avoid(column)]
    else:
        output["paths"] = [
            {"moves": [edge.move for edge in path if edge.move is not None],
             "cost": form, "valid_vertices": vertices(query.region(form), graph.dimension)}
            for path, form in query.paths()
        ]
    print(dumps(output, indent=2, default=encode_rational))
