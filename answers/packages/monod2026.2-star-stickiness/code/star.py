"""Rational ultrametric input, directional scores, balanced flow, and star tests."""
from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True)
class Observation:
    minimum: frozenset
    maximum: frozenset
    weighted_radius: Fraction
    mass: Fraction


def exact(value):
    if isinstance(value, bool) or not isinstance(value, (int, Fraction, str)):
        raise ValueError("use integers or rational strings for coordinates and weights")
    return Fraction(value)


def vector(n, coordinates):
    if type(n) is not int or n < 3:
        raise ValueError("at least three leaves required")
    pairs = tuple(combinations(range(n), 2))
    d = {p: exact(value) for p, value in zip(pairs, coordinates, strict=True)}
    for i, j, k in combinations(range(n), 3):
        times = sorted([d[i, j], d[i, k], d[j, k]])
        if times[-1] != times[-2]:
            raise ValueError("observations and candidates must be ultrametric")
    return d


def extrema(d, weight):
    weight = exact(weight)
    if weight < 0:
        raise ValueError("nonnegative weights required")
    lo, hi = min(d.values()), max(d.values())
    return Observation(frozenset(p for p in d if d[p] == lo),
                       frozenset(p for p in d if d[p] == hi),
                       weight * (hi - lo), weight)


def summarize(n, coordinates, weight=1):
    return extrema(vector(n, coordinates), weight)


def half_slope(observations, within):
    return sum((o.weighted_radius * (bool(o.maximum & within) - (o.minimum <= within))
                for o in observations), Fraction(0))


def component_partition(n, edges):
    adjacent = [[] for _ in range(n)]
    for i, j in edges:
        adjacent[i].append(j)
        adjacent[j].append(i)
    remaining = set(range(n))
    result = []
    while remaining:
        root = min(remaining)
        queue = [root]
        remaining.remove(root)
        for q in queue:
            for p in adjacent[q]:
                if p in remaining:
                    remaining.remove(p)
                    queue.append(p)
        result.append(tuple(sorted(queue)))
    return tuple(result)


def within_pairs(partition):
    return frozenset(edge for block in partition for edge in combinations(block, 2))


def max_flow_cut(capacities, start, goal):
    """Edmonds–Karp flow on an acyclic graph, with its final residual cut."""
    residual = defaultdict(Fraction, capacities)
    adjacent = defaultdict(set)
    for a, b in capacities:
        adjacent[a].add(b)
        adjacent[b].add(a)
    adjacent = {key: sorted(values) for key, values in adjacent.items()}
    total = Fraction(0)
    while True:
        parents = {start: start}
        queue = deque([start])
        while queue and goal not in parents:
            a = queue.popleft()
            for b in adjacent.get(a, ()):
                if b not in parents and residual[a, b] > 0:
                    parents[b] = a
                    queue.append(b)
        if goal not in parents:
            flow = {edge: cap - residual[edge] for edge, cap in capacities.items()}
            return total, frozenset(parents), flow
        path = []
        current = goal
        while current != start:
            parent = parents[current]
            path.append((parent, current))
            current = parent
        amount = min(residual[edge] for edge in path)
        for a, b in path:
            residual[a, b] -= amount
            residual[b, a] += amount
        total += amount


def balanced_flow(observations):
    """Return the minimum half-slope, a minimizing mask and the arc flows."""
    start, goal = ("s",), ("t",)
    weight = sum((obs.weighted_radius for obs in observations), Fraction(0))
    if sum(obs.mass for obs in observations) <= 0:
        raise ValueError("observations need positive total weight")
    capacities = {}
    for i, obs in enumerate(observations):
        if not obs.weighted_radius:
            continue
        lo, hi = ("lo", i), ("hi", i)
        capacities[start, lo] = obs.weighted_radius
        capacities[hi, goal] = obs.weighted_radius
        for a in obs.minimum:
            capacities[lo, ("pair", a)] = weight + 1
        for b in obs.maximum:
            capacities[("pair", b), hi] = weight + 1
    value, cut, flow = max_flow_cut(capacities, start, goal)
    selected = frozenset(v[1] for v in cut if v[0] == "pair")
    return value - weight, selected, flow


def star_test(n, observations):
    """Determine star optimality by one max flow and return a negative partition if any."""
    slope, selected, _ = balanced_flow(observations)
    if slope == 0:
        return True, None, Fraction(0)
    partition = component_partition(n, selected)
    return False, partition, half_slope(observations, within_pairs(partition))


def nonunique_at_star(n, observations):
    """Find a nontrivial flat partition if the optimal star is nonunique."""
    if any(o.mass > 0 and o.weighted_radius == 0 for o in observations):
        return None
    requires = defaultdict(set)
    for obs in observations:
        if obs.mass > 0:
            for b in obs.maximum:
                requires[b].update(obs.minimum)

    for seed in combinations(range(n), 2):
        reached, waiting = {seed}, [seed]
        owner = list(range(n))
        groups = [[i] for i in range(n)]
        for a, b in waiting:
            x, y = owner[a], owner[b]
            if x == y:
                continue
            if len(groups[x]) < len(groups[y]):
                x, y = y, x
            for j in groups[y]:
                owner[j] = x
            for i in groups[x]:
                for j in groups[y]:
                    pair = min(i, j), max(i, j)
                    for q in requires[pair] - reached:
                        reached.add(q)
                        waiting.append(q)
            groups[x].extend(groups[y])
            groups[y].clear()
        partition = tuple(sorted(tuple(sorted(group)) for group in groups if group))
        if len(partition) > 1:
            return partition
    return None
