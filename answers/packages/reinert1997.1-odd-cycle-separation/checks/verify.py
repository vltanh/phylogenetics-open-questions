"""Generate marked sparse trace instances and separate their odd-cycle cuts."""

from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, permutations, product
from json import dumps, load
from pathlib import Path
from random import Random
from sys import argv


def edge(u, v):
    return min(u, v), max(u, v)


def trace_instance(n, edges):
    """Return the number of residue positions, order arcs, and match endpoints."""
    matches = {("x", v): (2 * v, 2 * v + 1) for v in range(n)}
    order = []
    next_position = 2 * n
    for u, v in sorted(edges):
        for a, b in ((u, v), (v, u)):
            tail, head = next_position, next_position + 1
            next_position += 2
            order.append((tail, head))
            matches["y", a, b, 0] = (2 * a, tail)
            matches["y", a, b, 1] = (head, 2 * b + 1)
    return next_position, order, matches


def attachments(u, v):
    return tuple(("y", a, b, side) for a, b in ((u, v), (v, u)) for side in (0, 1))


def acyclic(vertices, arcs):
    outgoing = {v: [] for v in vertices}
    indegree = dict.fromkeys(outgoing, 0)
    for u, v in arcs:
        outgoing[u].append(v)
        indegree[v] += 1
    queue = [v for v in indegree if indegree[v] == 0]
    count = 0
    while queue:
        u = queue.pop()
        count += 1
        for v in outgoing[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    return count == len(indegree)


def is_trace(instance, selected):
    """Directly contract chosen matches and test the quotient order graph."""
    n, order, matches = instance
    parent = list(range(n))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for name in selected:
        u, v = matches[name]
        parent[find(u)] = find(v)
    return acyclic({find(u) for u in range(n)}, [(find(u), find(v)) for u, v in order])


def projected_acyclic(n, edges, selected):
    chosen = {v for v in range(n) if ("x", v) in selected}
    arcs = [
        (a, b)
        for u, v in edges
        for a, b in ((u, v), (v, u))
        if a in chosen and b in chosen and all(("y", a, b, side) in selected for side in (0, 1))
    ]
    return acyclic(chosen, arcs)


def cut_support(vertices, conflicts):
    return {("x", v) for v in vertices} | {
        match for u, v in conflicts for match in attachments(u, v)
    }


def cycle_edges(cycle):
    return tuple(edge(u, v) for u, v in zip(cycle, cycle[1:] + cycle[:1]))


def cheapest_odd_cycle(n, lengths):
    """Dijkstra on the parity cover, breaking weight ties by fewer steps."""
    adjacency = [[] for _ in range(n)]
    for (u, v), length in lengths.items():
        adjacency[u].append((v, length))
        adjacency[v].append((u, length))
    best = None
    winner = None
    for root in range(n):
        start, end = (root, 0), (root, 1)
        distances = {start: (Fraction(0), 0)}
        predecessor = {}
        queue = [(Fraction(0), 0, start)]
        while queue:
            length, steps, state = heappop(queue)
            if (length, steps) != distances[state]:
                continue
            if best is not None and (length, steps) >= best:
                break
            if state == end:
                best = length, steps
                walk = []
                while state != start:
                    walk.append(state[0])
                    state = predecessor[state]
                winner = (root, *reversed(walk[1:]))
                break
            u, parity = state
            for v, weight in adjacency[u]:
                target = v, 1 - parity
                candidate = length + weight, steps + 1
                if target not in distances or candidate < distances[target]:
                    distances[target] = candidate
                    predecessor[target] = state
                    heappush(queue, (*candidate, target))
    if best is None:
        return None
    assert len(winner) == len(set(winner)) == best[1]
    return best[0], winner


def separate(n, edges, point):
    """Return a precondition pair cut or an exact odd-cycle cut with violation."""
    lengths = {}
    for u, v in sorted(edges):
        deficit = sum(1 - point[match] for match in attachments(u, v))
        xu, xv = point["x", u], point["x", v]
        if xu + xv > 1 + deficit:
            return "mixed_cycle", cut_support((u, v), ((u, v),)), 5
        lengths[u, v] = 1 - xu - xv + 2 * deficit
    best = cheapest_odd_cycle(n, lengths)
    if best is None or best[0] >= 1:
        return None
    _, cycle = best
    return "odd_cycle", cut_support(cycle, cycle_edges(cycle)), len(cycle) // 2 + 4 * len(cycle)


def simple_cycles(n, edges):
    for size in range(3, n + 1, 2):
        for vertices in combinations(range(n), size):
            for rest in permutations(vertices[1:]):
                if rest[0] > rest[-1]:
                    continue
                cycle = (vertices[0], *rest)
                if all(e in edges for e in cycle_edges(cycle)):
                    yield cycle


def maximum_stable_sets(vertices, edges):
    for size in range(len(vertices), -1, -1):
        stable = [
            frozenset(group)
            for group in combinations(vertices, size)
            if not any(u in group and v in group for u, v in edges)
        ]
        if stable:
            return stable


def rank(vectors):
    pivots = {}
    for vector in vectors:
        for i in range(len(vector)):
            value = vector[i]
            if not value:
                continue
            if i not in pivots:
                pivots[i] = [entry / value for entry in vector]
                break
            vector = [entry - value * basis for entry, basis in zip(vector, pivots[i])]
    return len(pivots)


def check_facet(n, edges, vertices, conflicts):
    instance = trace_instance(n, edges)
    all_matches = sorted(instance[2])
    support = cut_support(vertices, conflicts)
    arms = support - {("x", v) for v in vertices}
    stable_sets = maximum_stable_sets(vertices, conflicts)
    alpha = len(stable_sets[0])
    tight = [arms | {("x", v) for v in stable} for stable in stable_sets]
    for u, v in conflicts:
        after = maximum_stable_sets(vertices, set(conflicts) - {edge(u, v)})
        assert len(after[0]) == alpha + 1
        for deleted in attachments(u, v):
            tight.append((arms - {deleted}) | {("x", w) for w in after[0]})
    for extra in set(all_matches) - support:
        tight.append(tight[0] | {extra})
    assert all(is_trace(instance, match_set) for match_set in tight)
    assert all(len(match_set & support) == alpha + len(arms) for match_set in tight)
    origin = tight[0]
    assert rank(
        [Fraction(int(name in row) - int(name in origin)) for name in all_matches]
        for row in tight[1:]
    ) == len(all_matches) - 1
    return len(tight)


def replay():
    random = Random(265281)
    counts = dict(quotient_comparisons=0, separator_comparisons=0, facet_certificates=0,
                  facet_tight_trace_counts=0, triangle_subsets=0, clique_reduction_cases=0)
    for n in range(3, 8):
        possible = tuple(combinations(range(n), 2))
        for trial in range(40):
            edges = {pair for pair in possible if random.randrange(2)}
            instance = trace_instance(n, edges)
            for _ in range(20):
                subset = {var for var in instance[2] if random.randrange(8) < 6}
                assert is_trace(instance, subset) == projected_acyclic(n, edges, subset)
                counts["quotient_comparisons"] += 1
            # Include dense feasible fractional points as well as points that
            # trigger the original mixed-cycle precondition.
            point = {
                var: Fraction(1) if var[0] == "y" and trial % 2 else Fraction(random.randrange(7), 6)
                for var in instance[2]
            }
            if trial % 2:
                for v in range(n):
                    point["x", v] = Fraction(random.randrange(4), 6)
            cut = separate(n, edges, point)
            if cut and cut[0] == "mixed_cycle":
                assert sum(point[var] for var in cut[1]) > cut[2]
            else:
                lengths = {
                    (u, v): 1 - point["x", u] - point["x", v]
                    + 2 * sum(1 - point[var] for var in attachments(u, v))
                    for u, v in edges
                }
                reference = min(
                    (sum(lengths[e] for e in cycle_edges(cycle)) for cycle in simple_cycles(n, edges)),
                    default=None,
                )
                found = cheapest_odd_cycle(n, lengths)
                assert (None if found is None else found[0]) == reference
                assert (cut is not None) == (reference is not None and reference < 1)
                if cut:
                    assert sum(point[var] for var in cut[1]) > cut[2]
            counts["separator_comparisons"] += 1
            for k in range(4, n + 2):
                point = {var: Fraction(1, k - 1) if var[0] == "x" else Fraction(1) for var in instance[2]}
                assert separate(n, edges, point) is None
                size = max(
                    (len(vs) for size in range(1, n + 1) for vs in combinations(range(n), size)
                     if all(e in edges for e in combinations(vs, 2))),
                    default=0,
                )
                assert (Fraction(size, k - 1) > 1) == (size >= k)
                counts["clique_reduction_cases"] += 1

    for n in (3, 5, 7, 9, 15):
        cycle = tuple(range(n))
        conflicts = set(cycle_edges(cycle))
        if n <= 9:
            for edges in (conflicts, set(combinations(range(n + 1), 2))):
                number = n + int(edges != conflicts)
                counts["facet_tight_trace_counts"] += check_facet(number, edges, cycle, conflicts)
                counts["facet_certificates"] += 1
        instance = trace_instance(n, conflicts)
        point = {var: Fraction(1, 2) if var[0] == "x" else Fraction(1) for var in instance[2]}
        cut = separate(n, conflicts, point)
        assert cut[0] == "odd_cycle" and sum(point[var] for var in cut[1]) - cut[2] == Fraction(1, 2)
        if n == 3:
            names = tuple(instance[2])
            for bits in product((False, True), repeat=len(names)):
                selected = {name for name, taken in zip(names, bits) if taken}
                feasible = is_trace(instance, selected)
                assert feasible == projected_acyclic(n, conflicts, selected)
                assert not feasible or len(selected) <= cut[2]
                counts["triangle_subsets"] += 1
    for n in range(3, 9):
        vertices = tuple(range(n))
        conflicts = set(combinations(vertices, 2))
        edges = set(combinations(range(n + 1), 2))
        counts["facet_tight_trace_counts"] += check_facet(n + 1, edges, vertices, conflicts)
        counts["facet_certificates"] += 1
    counts["cycle_objective_gaps"] = {str(n): "1/2" for n in (3, 5, 7, 9, 15)}
    return counts


def run_from_file(path):
    with Path(path).open() as file:
        data = load(file, parse_float=Fraction)
    n = len(data["x"])
    edges = set()
    point = {("x", i): Fraction(value) for i, value in enumerate(data["x"])}
    for entry in data["edges"]:
        u, v = entry["vertices"]
        if not 0 <= u < v < n or (u, v) in edges or len(entry["y"]) != 4:
            raise ValueError("Edge records must be unique increasing vertex pairs with four values")
        edges.add((u, v))
        point.update(zip(attachments(u, v), map(Fraction, entry["y"])))
    if any(not 0 <= value <= 1 for value in point.values()):
        raise ValueError("Coordinates must lie in [0, 1]")
    cut = separate(n, edges, point)
    if cut is None:
        return None
    kind, support, rhs = cut
    return {"type": kind, "support": sorted(support), "rhs": rhs,
            "violation": str(sum(point[var] for var in support) - rhs)}


if __name__ == "__main__":
    print(dumps(run_from_file(argv[1]) if len(argv) > 1 else replay(), indent=2))
