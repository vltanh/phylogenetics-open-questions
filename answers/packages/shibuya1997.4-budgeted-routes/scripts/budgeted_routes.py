#!/usr/bin/env python3
"""Exact tariff sensitivity for resource-budgeted routes."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from itertools import count, pairwise
import json
from pathlib import Path
from typing import NamedTuple


class Line(NamedTuple):
    intercept: Fraction
    slope: Fraction

    def at(self, parameter):
        return self.intercept + self.slope * parameter


class Road(NamedTuple):
    head: str
    resource: int
    cost: Line
    index: int


class RouteProblem:
    def __init__(self, roads, source, target, budget, multipliers=(0, 1, 4)):
        self.source, self.target = source, target
        self.budget = budget
        if type(budget) is not int or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        self.start = (source, budget)
        self.forward = defaultdict(list)
        incoming = defaultdict(list)
        self.lines = []
        for index, (start, head, resource, time, toll) in enumerate(roads):
            if type(resource) is not int or resource <= 0:
                raise ValueError("road resource use must be a positive integer")
            line = Line(Fraction(time), Fraction(toll))
            if min(line) < 0:
                raise ValueError("time and toll must be nonnegative")
            self.lines.append(line)
            if start != target:
                edge = Road(head, resource, line, index)
                self.forward[start].append(edge)
                incoming[head].append((start, edge))
        self.incoming = incoming
        self.multipliers = sorted({Fraction(m) for m in multipliers} | {0})
        if self.multipliers[0] < 0:
            raise ValueError("resource multipliers must be nonnegative")
        self.min_resource, self.resource_tree = self.reverse_distances(lambda road: road.resource)

    def reverse_distances(self, cost):
        distance = {self.target: 0}
        tree = {}
        stamps = count()
        queue = [(0, next(stamps), self.target)]
        while queue:
            d, _, end = heappop(queue)
            if d != distance[end]:
                continue
            for start, road in self.incoming[end]:
                candidate = d + cost(road)
                if start not in distance or candidate < distance[start]:
                    distance[start] = candidate
                    tree[start] = road
                    heappush(queue, (candidate, next(stamps), start))
        return distance, tree

    def cheapest_resource_route(self):
        if self.min_resource.get(self.source, self.budget + 1) > self.budget:
            return None
        path = []
        vertex = self.source
        while vertex != self.target:
            road = self.resource_tree[vertex]
            path.append(road.index)
            vertex = road.head
        return tuple(path)

    def line(self, route):
        return Line(sum(self.lines[i].intercept for i in route),
                    sum(self.lines[i].slope for i in route))

    def edges(self, state):
        location, remaining = state
        for road in self.forward[location]:
            left = remaining - road.resource
            if self.min_resource.get(road.head, self.budget + 1) <= left:
                yield road, (road.head, left)

    def solve(self, parameter, epsilon=0):
        return self._solve(parameter, epsilon)

    def _solve(self, parameter, epsilon=0, *, upper_line=None):
        t, epsilon = Fraction(parameter), Fraction(epsilon)
        if t < 0 or epsilon < 0:
            raise ValueError("tariff and tolerance must be nonnegative")
        witness = self.cheapest_resource_route()
        if witness is None:
            return FixedTariff(self, t, epsilon, set())
        incumbent = self.line(witness).at(t)
        if upper_line is not None:
            # Internal caller passes a line of a feasible route from an earlier oracle call.
            incumbent = min(incumbent, upper_line.at(t))
        weighted_suffixes = [
            (mu, self.reverse_distances(lambda road: road.cost.at(t) + mu * road.resource)[0])
            for mu in self.multipliers
        ]

        def h(state):
            vertex, r = state
            return max(cost[vertex] - mu * r for mu, cost in weighted_suffixes)

        prefix = {self.start: 0}
        stamps = count()
        queue = [(h(self.start), next(stamps), 0, self.start)]
        visited = set()
        while queue:
            f, _, spent, state = heappop(queue)
            if f > incumbent + epsilon:
                break
            if spent != prefix[state]:
                continue
            visited.add(state)
            if state[0] == self.target:
                incumbent = min(incumbent, spent)
                continue
            for road, successor in self.edges(state):
                candidate = spent + road.cost.at(t)
                estimate = candidate + h(successor)
                if estimate <= incumbent + epsilon and (
                        successor not in prefix or candidate < prefix[successor]):
                    prefix[successor] = candidate
                    heappush(queue, (estimate, next(stamps), candidate, successor))
        return FixedTariff(self, t, epsilon, visited)


class FixedTariff:
    def __init__(self, problem, tariff, epsilon, visited):
        self.problem = problem
        self.tariff = tariff
        self.epsilon = epsilon
        self.visited = visited
        self.distance = {}
        self.slopes = {}
        self.tree = {}
        self.sidetracks = {}
        # Every successor has smaller remaining resource.
        for state in sorted(visited, key=lambda s: s[1]):
            if state[0] == problem.target:
                self.distance[state] = 0
                self.slopes[state] = (0, 0)
                self.sidetracks[state] = []
                continue
            options = []
            for road, successor in problem.edges(state):
                if successor in self.distance:
                    total = road.cost.at(tariff) + self.distance[successor]
                    options.append((total, road.index, road, successor))
            if not options:
                continue
            options.sort()
            best, _, tree_road, tree_successor = options[0]
            self.distance[state] = best
            self.tree[state] = (tree_road, tree_successor)
            active = [(r.cost.slope, self.slopes[v]) for total, _, r, v in options if total == best]
            self.slopes[state] = (min(x + y[0] for x, y in active),
                                  max(x + y[1] for x, y in active))
            self.sidetracks[state] = [(total - best, road, successor)
                                     for total, _, road, successor in options[1:]]

    @property
    def optimum(self):
        return self.distance.get(self.problem.start)

    def support(self):
        if self.optimum is None:
            return None
        return tuple(Line(self.optimum - slope * self.tariff, slope)
                     for slope in self.slopes[self.problem.start])

    def expand(self, deviations):
        state = self.problem.start
        path = []
        for tail, road, head in deviations:
            while state != tail:
                tree_edge, state = self.tree[state]
                path.append(tree_edge.index)
            path.append(road.index)
            state = head
        while state in self.tree:
            road, state = self.tree[state]
            path.append(road.index)
        return tuple(path)

    def routes(self):
        """Yield all routes within tolerance in nondecreasing original cost."""
        if self.optimum is None:
            return
        # Explicit Eppstein sidetrack tree. Each child inserts one more sidetrack.
        limit = self.optimum + self.epsilon
        stamps = count()
        queue = [(self.optimum, next(stamps), self.problem.start, ())]
        while queue:
            cost, _, next_tail, chosen = heappop(queue)
            yield cost, self.expand(chosen)
            while next_tail in self.tree:
                for excess, road, head in self.sidetracks[next_tail]:
                    if cost + excess > limit:
                        break
                    heappush(queue, (cost + excess, next(stamps), head,
                                     chosen + ((next_tail, road, head),)))
                _, next_tail = self.tree[next_tail]


def tariff_checkpoints(problem, lo, hi):
    """Return all parameter endpoints and interior changes of optimal slope."""
    if lo < 0 or lo > hi:
        raise ValueError("expected 0 <= lower tariff <= upper tariff")

    @cache
    def support(t, upper=None):
        return problem._solve(t, upper_line=upper).support()

    low = support(lo)
    if low is None:
        return []
    if lo == hi:
        return [lo]
    points = {lo, hi}
    pending = [(low[0], support(hi)[1])]
    while pending:
        left, right = pending.pop()
        if left == right:
            continue
        cross = Fraction(right.intercept - left.intercept) / (left.slope - right.slope)
        small, big = support(cross, left)
        if small.at(cross) == left.at(cross):
            points.add(cross)
        else:
            pending.extend(((left, big), (small, right)))
            if small != big:
                points.add(cross)
    return sorted(points)


def validity_interval(line, points, hit, epsilon):
    """Find exact edges of one route's convex regret sublevel set."""
    def slack(index):
        t, optimum = points[index]
        return line.at(t) - optimum - epsilon

    def crossing(i, j):
        t, u = points[i][0], points[j][0]
        left, right = slack(i), slack(j)
        return t + (u - t) * (-left) / (right - left)

    left, right = 0, hit
    while left < right:
        mid = (left + right) // 2
        if slack(mid) <= 0:
            right = mid
        else:
            left = mid + 1
    first = left

    left, right = hit, len(points) - 1
    while left < right:
        mid = (left + right + 1) // 2
        if slack(mid) <= 0:
            left = mid
        else:
            right = mid - 1
    last = left
    begin = points[0][0] if first == 0 else crossing(first - 1, first)
    end = points[-1][0] if last == len(points) - 1 else crossing(last, last + 1)
    return begin, end


def sweep(problem, lo, hi, epsilon=0):
    lo, hi, epsilon = Fraction(lo), Fraction(hi), Fraction(epsilon)
    if epsilon < 0:
        raise ValueError("tolerance must be nonnegative")
    checkpoints = tariff_checkpoints(problem, lo, hi)
    if not checkpoints:
        return {"checkpoints": [], "open_cells": [], "routes": []}
    first_hits = {}
    envelope = []
    at_points = []
    for index, point in enumerate(checkpoints):
        exact = problem.solve(point, epsilon)
        # The smaller slope at the left endpoint takes over on the following cell.
        envelope.append(exact.support()[0])
        at_points.append({"tariff": point, "optimum": exact.optimum, "settled": len(exact.visited)})
        for _, path in exact.routes():
            first_hits.setdefault(path, index)
    if len(envelope) > 1:
        envelope.pop()
    intervals = []
    costs = [(p["tariff"], p["optimum"]) for p in at_points]
    for path in sorted(first_hits):
        line = problem.line(path)
        valid = validity_interval(line, costs, first_hits[path], epsilon)
        intervals.append({"road_indices": path, "line": line, "tariff_interval": valid})
    pieces = [{"from": a, "to": b, "optimum_line": line}
              for (a, b), line in zip(pairwise(checkpoints), envelope)]
    return {"checkpoints": at_points, "open_cells": pieces, "routes": intervals}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("--tariff", type=Fraction)
    task.add_argument("--interval", nargs=2, type=Fraction)
    parser.add_argument("--epsilon", type=Fraction, default=0)
    args = parser.parse_args()
    problem = RouteProblem(**json.loads(args.input.read_text(), parse_float=Fraction))
    if args.interval is not None:
        out = sweep(problem, *args.interval, args.epsilon)
    else:
        result = problem.solve(args.tariff, args.epsilon)
        out = {"optimum": result.optimum, "settled": len(result.visited),
               "routes": [{"cost": c, "road_indices": path} for c, path in result.routes()]}
    print(json.dumps(out, default=str, indent=2))


if __name__ == "__main__":
    main()
