#!/usr/bin/env python3
"""Exact small-instance enumeration and one-parameter affine SP alignment."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from typing import NamedTuple


class Line(NamedTuple):
    intercept: Fraction
    slope: Fraction

    def at(self, parameter):
        return self.intercept + parameter * self.slope


ZERO = Line(0, 0)


def parse_line(raw):
    values = raw if isinstance(raw, (list, tuple)) else (raw, 0)
    return Line(*(Fraction(x) for x in values))


class Edge(NamedTuple):
    destination: tuple
    mask: int
    cost: Line


def after_column(shape, mask):
    return tuple(ir for block in shape if (ir := block & ~mask)) + (mask,)


@cache
def shape_ranks(shape):
    ranks = [0] * sum(block.bit_count() for block in shape)
    for rank, block in enumerate(shape):
        while block:
            bit = block & -block
            ranks[bit.bit_length() - 1] = rank
            block ^= bit
    return tuple(ranks)


class AlignmentGraph:
    def __init__(self, words, *, gap_open=1, gap_extend=1, match=0, mismatch=3,
                 substitution=None, pair_weights=None, reference=None, departures=None):
        self.words = tuple(words)
        self.lengths = tuple(map(len, self.words))
        self.total = sum(self.lengths)
        d = len(self.words)
        if d < 2 or any("-" in word for word in self.words):
            raise ValueError("supply at least two ungapped strings")
        self.pairs = tuple(combinations(range(d), 2))
        weights = [Fraction(x) for x in pair_weights] if pair_weights is not None else [1] * len(self.pairs)
        if len(weights) != len(self.pairs) or any(x < 0 for x in weights):
            raise ValueError("pair_weights must give one nonnegative weight per pair")
        self.weighted_pairs = tuple((i, j, weight) for (i, j), weight in zip(self.pairs, weights) if weight)
        self.gap_open = parse_line(gap_open)
        self.gap_extend = parse_line(gap_extend)
        self.match = parse_line(match)
        self.mismatch = parse_line(mismatch)
        self.substitution = {(a, b): parse_line(cost) for a, row in (substitution or {}).items()
                             for b, cost in row.items()}
        self.ref_next = None
        self.departures = departures
        if departures is not None and (type(departures) is not int or departures < 0 or reference is None):
            raise ValueError("a departure count requires a reference and a nonnegative integer")
        if reference is not None and departures is None:
            raise ValueError("a reference requires a departure count")
        if reference is not None:
            self.ref_next = self.reference_edges(reference)
        self.start = ((0,) * d, ((1 << d) - 1,), 0)
        self.vertices = []
        self.successors = {}
        self.build()

    def reference_edges(self, masks):
        x = (0,) * len(self.lengths)
        ref = {}
        for mask in masks:
            if (type(mask) is not int or not 0 < mask < (1 << len(x))
                    or any(mask & (1 << i) and x[i] == n for i, n in enumerate(self.lengths))):
                raise ValueError("reference masks must consume legal next residues")
            ref[x] = mask
            x = self.advance(x, mask)
        if x != self.lengths:
            raise ValueError("reference masks must finish the grid path")
        return ref

    @staticmethod
    def advance(x, mask):
        return tuple(p + bool(mask & (1 << i)) for i, p in enumerate(x))

    def edge_line(self, x, shape, mask):
        a_cost = b_cost = 0
        ranks = shape_ranks(shape)
        for i, j, weight in self.weighted_pairs:
            left, right = bool(mask & (1 << i)), bool(mask & (1 << j))
            if left and right:
                a, b = self.words[i][x[i]], self.words[j][x[j]]
                inc = self.substitution.get((a, b), self.match if a == b else self.mismatch)
                a_cost += weight * inc.intercept
                b_cost += weight * inc.slope
            elif left or right:
                a_cost += weight * self.gap_extend.intercept
                b_cost += weight * self.gap_extend.slope
                previous = (ranks[i] > ranks[j]) - (ranks[i] < ranks[j])
                if int(left) - int(right) != previous:
                    a_cost += weight * self.gap_open.intercept
                    b_cost += weight * self.gap_open.slope
        return Line(a_cost, b_cost)

    def build(self):
        levels = defaultdict(dict)
        levels[0][self.start] = None
        for rank in range(self.total + 1):
            for state in levels.pop(rank, {}):
                self.vertices.append(state)
                x, shape, used = state
                available = sum(1 << i for i, n in enumerate(self.lengths) if x[i] < n)
                edges = []
                ref_mask = self.ref_next.get(x) if self.ref_next is not None else None
                mask = available
                while mask:
                    next_used = used + (ref_mask is not None and ref_mask != mask)
                    if self.departures is None or next_used <= self.departures:
                        destination = (self.advance(x, mask), after_column(shape, mask), next_used)
                        levels[rank + mask.bit_count()][destination] = None
                        edges.append(Edge(destination, mask, self.edge_line(x, shape, mask)))
                    mask = (mask - 1) & available
                self.successors[state] = edges

    def terminal(self, state):
        return state[0] == self.lengths and (self.departures is None or state[2] == self.departures)

    def solve(self, parameter):
        return FixedParameter(self, Fraction(parameter))


class FixedParameter:
    def __init__(self, graph, parameter):
        self.graph = graph
        self.parameter = parameter
        self.distance = {}
        self.slope_limits = {}
        self.successors = {}
        for state in reversed(graph.vertices):
            if graph.terminal(state):
                self.distance[state] = 0
                self.slope_limits[state] = (0, 0)
                self.successors[state] = []
                continue
            options = []
            for edge in graph.successors[state]:
                if edge.destination in self.distance:
                    extra = edge.cost.at(parameter)
                    options.append((extra + self.distance[edge.destination], edge.mask, edge, extra))
            if not options:
                continue
            options.sort()
            self.successors[state] = options
            best = options[0][0]
            self.distance[state] = best
            min_slope = max_slope = None
            for bound, _, edge, _ in options:
                if bound > best:
                    break
                low, high = self.slope_limits[edge.destination]
                low += edge.cost.slope
                high += edge.cost.slope
                min_slope = low if min_slope is None else min(min_slope, low)
                max_slope = high if max_slope is None else max(max_slope, high)
            self.slope_limits[state] = (min_slope, max_slope)

    @property
    def optimum(self):
        return self.distance.get(self.graph.start)

    def support(self):
        if self.optimum is None:
            raise ValueError("the constrained alignment family is empty")
        low, high = self.slope_limits[self.graph.start]
        return (Line(self.optimum - self.parameter * low, low),
                Line(self.optimum - self.parameter * high, high))

    def count_optima(self):
        counts = {}
        for state in reversed(self.graph.vertices):
            if self.graph.terminal(state):
                counts[state] = 1
            elif state in self.distance:
                counts[state] = 0
                for bound, _, edge, _ in self.successors[state]:
                    if bound > self.distance[state]:
                        break
                    counts[state] += counts[edge.destination]
        return counts.get(self.graph.start, 0)

    def threshold(self, epsilon, baseline):
        if epsilon < 0:
            raise ValueError("epsilon must be nonnegative")
        if self.optimum is None:
            return None
        return (self.optimum if baseline is None else baseline) + epsilon

    def paths(self, epsilon=0, *, baseline=None):
        """Yield (score, mask sequence) for every alignment within epsilon."""
        limit = self.threshold(epsilon, baseline)
        if limit is None or self.optimum > limit:
            return
        stack = [(self.graph.start, 0, iter(self.successors[self.graph.start]))]
        path = []
        while stack:
            state, score, options = stack[-1]
            if self.graph.terminal(state):
                yield score, tuple(path)
                candidate = None
            else:
                candidate = next(options, None)
            if candidate is not None and score + candidate[0] <= limit:
                _, mask, edge, extra = candidate
                path.append(mask)
                stack.append((edge.destination, score + extra, iter(self.successors[edge.destination])))
            else:
                stack.pop()
                if path:
                    path.pop()

    def possible_columns(self, epsilon=0, *, baseline=None):
        """Return coordinate/mask pairs supported by at least one near-optimal path."""
        limit = self.threshold(epsilon, baseline)
        if limit is None or self.optimum > limit:
            return set()
        prefix = {self.graph.start: 0}
        supported = set()
        for state in self.graph.vertices:
            if state not in prefix:
                continue
            for bound, mask, edge, extra in self.successors.get(state, []):
                if prefix[state] + bound > limit:
                    break
                supported.add((state[0], mask))
                dest = edge.destination
                candidate = prefix[state] + extra
                prefix[dest] = min(prefix.get(dest, candidate), candidate)
        return supported


class Cell(NamedTuple):
    begin: Fraction
    end: Fraction
    representative: Fraction


def diagram(graph, begin, end):
    """Return all singleton endpoints/breakpoints and intervening open intervals."""
    begin, end = Fraction(begin), Fraction(end)
    if begin > end:
        raise ValueError("begin must not exceed end")
    @cache
    def support(t):
        result = graph.solve(t)
        return result.support() if result.optimum is not None else None

    initial = support(begin)
    if initial is None:
        return []
    points = {begin, end}
    if begin < end:
        queue = [(initial[0], support(end)[1])]
        while queue:
            left, right = queue.pop()
            if left == right:
                continue
            cross = (right.intercept - left.intercept) / (left.slope - right.slope)
            smallest, largest = support(cross)
            if smallest.at(cross) == left.at(cross):
                points.add(cross)
            else:
                queue.extend(((left, largest), (smallest, right)))
                if smallest != largest:
                    points.add(cross)
    points = sorted(points)
    cells = []
    for i, point in enumerate(points):
        if i:
            prev = points[i - 1]
            cells.append(Cell(prev, point, (prev + point) / 2))
        cells.append(Cell(point, point, point))
    return cells


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("--value", type=Fraction)
    task.add_argument("--interval", nargs=2, type=Fraction)
    parser.add_argument("--epsilon", type=Fraction, default=0)
    parser.add_argument("--list-alignments", action="store_true")
    parser.add_argument("--global-baseline", action="store_true")
    args = parser.parse_args()
    if args.epsilon < 0:
        parser.error("epsilon must be nonnegative")
    if args.interval is not None and args.epsilon:
        parser.error("--epsilon with --interval does not define a parametric near-optimal diagram")
    if args.epsilon and not args.list_alignments:
        parser.error("--epsilon requires --list-alignments")
    if args.global_baseline and (args.interval is not None or not args.list_alignments):
        parser.error("--global-baseline requires --value and --list-alignments")
    raw = json.loads(args.input.read_text(), parse_float=Fraction)
    graph = AlignmentGraph(**raw)
    baseline = None
    if args.global_baseline:
        baseline = AlignmentGraph(**{k: v for k, v in raw.items() if k not in {"reference", "departures"}}).solve(args.value).optimum

    def encoded(result):
        rec = {"value": result.parameter, "optimum": result.optimum,
               "optimal_path_count": result.count_optima()}
        if args.list_alignments:
            rec["paths"] = [{"cost": cost, "masks": path} for cost, path in result.paths(args.epsilon, baseline=baseline)]
        return rec

    if args.interval is None:
        report = encoded(graph.solve(args.value))
    else:
        report = []
        for cell in diagram(graph, *args.interval):
            entry = encoded(graph.solve(cell.representative))
            entry.update({"lower": cell.begin, "upper": cell.end, "open": cell.begin != cell.end})
            report.append(entry)
    print(json.dumps(report, default=str, indent=2))


if __name__ == "__main__":
    main()
