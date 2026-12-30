"""Exact full-triplet optimization in the bounded-generator representation.

The catalogue contains the binary generators through level two. Reconstruction
returns an explicit graph. Scores use integer arithmetic.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
from math import comb


@dataclass(frozen=True)
class Core:
    name: str
    vertices: int
    edges: tuple[tuple[int, int], ...]
    sinks: tuple[int, ...]
    reticulations: int


CORES = (
    Core("L1", 2, ((0, 1), (0, 1)), (1,), 1),
    Core("L2a", 4, ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3)), (3,), 2),
    Core("L2d", 4, ((0, 1), (0, 3), (1, 2), (1, 2), (2, 3)), (3,), 2),
    Core("L2c", 5, ((0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4)), (3, 4), 2),
    Core("L2b", 5, ((0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4)), (3, 4), 2),
)


@dataclass
class Graph:
    edges: list[tuple[int, int]]
    leaves: list[int]
    vertices: int
    root: int


def topological_order(graph: Graph) -> list[int]:
    children = defaultdict(list)
    indegree = [0] * graph.vertices
    for u, v in graph.edges:
        children[u].append(v)
        indegree[v] += 1
    queue = deque(i for i, d in enumerate(indegree) if d == 0)
    order = []
    while queue:
        u = queue.popleft()
        order.append(u)
        for v in children[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    if len(order) != graph.vertices:
        raise ValueError("directed cycle")
    return order


def validate_graph(graph: Graph, bound: int = 2) -> dict:
    if len(set(graph.edges)) != len(graph.edges):
        raise ValueError("parallel arcs")
    inc = Counter(v for _, v in graph.edges)
    out = Counter(u for u, _ in graph.edges)
    leaves = set(graph.leaves)
    retics = []
    if len(leaves) != len(graph.leaves):
        raise ValueError("repeated leaf")
    for v in range(graph.vertices):
        degree = (inc[v], out[v])
        if len(leaves) == 1 and graph.vertices == 1:
            assert degree == (0, 0)
        elif v == graph.root:
            assert degree == (0, 2), (v, degree)
        elif v in leaves:
            assert degree == (1, 0), (v, degree)
        elif degree == (2, 1):
            retics.append(v)
        else:
            assert degree == (1, 2), (v, degree)
    assert {v for v in range(graph.vertices) if out[v] == 0} == leaves
    topological_order(graph)
    # Independent Tarjan edge-stack biconnected-component computation.
    adj = defaultdict(list)
    for e, (u, v) in enumerate(graph.edges):
        adj[u].append((v, e))
        adj[v].append((u, e))
    clock = 0
    discovery = {}
    low = {}
    stack = []
    components = []

    def dfs(u, parent_edge=-1):
        nonlocal clock
        clock += 1
        discovery[u] = low[u] = clock
        for v, e in adj[u]:
            if e == parent_edge:
                continue
            if v not in discovery:
                stack.append(e)
                dfs(v, e)
                low[u] = min(low[u], low[v])
                if low[v] >= discovery[u]:
                    component = set()
                    while True:
                        q = stack.pop()
                        component.update(graph.edges[q])
                        if q == e:
                            break
                    components.append(component)
            elif discovery[v] < discovery[u]:
                stack.append(e)
                low[u] = min(low[u], discovery[v])

    dfs(graph.root)
    assert len(discovery) == graph.vertices
    level = max((len(set(retics) & c) for c in components if len(c) > 2), default=0)
    assert level <= bound, (level, bound)
    return {
        "vertices": graph.vertices,
        "leaves": len(leaves),
        "reticulations": len(retics),
        "level": level,
    }


def displayed_triplets(graph: Graph) -> set[tuple[int, int, int]]:
    """Direct enumeration by independent choices of reticulation parents."""
    parents = defaultdict(list)
    for u, v in graph.edges:
        parents[v].append(u)
    retics = [v for v in range(graph.vertices) if len(parents[v]) == 2]
    order = topological_order(graph)
    answer = set()
    leaf_index = {v: i for i, v in enumerate(graph.leaves)}
    for choices in product((0, 1), repeat=len(retics)):
        omitted = {(parents[v][1 - b], v) for v, b in zip(retics, choices)}
        children = defaultdict(list)
        for u, v in graph.edges:
            if (u, v) not in omitted:
                children[u].append(v)
        descendants = [0] * graph.vertices
        for u in reversed(order):
            mask = (1 << leaf_index[u]) if u in leaf_index else 0
            for v in children[u]:
                mask |= descendants[v]
            descendants[u] = mask
        for a, b, c in combinations(range(len(graph.leaves)), 3):
            for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
                pair = (1 << x) | (1 << y)
                outside = 1 << z
                if any(
                    mask & pair == pair and not mask & outside for mask in descendants
                ):
                    answer.add((min(x, y), max(x, y), z))
    return answer


def build(plan: dict) -> Graph:
    edges = []
    leaves = []
    next_vertex = 0

    def new():
        nonlocal next_vertex
        v = next_vertex
        next_vertex += 1
        return v

    def visit(node):
        if node["kind"] == "leaf":
            v = new()
            leaves.append(v)
            return v
        if node["kind"] == "tree":
            v = new()
            for child in node["children"]:
                edges.append((v, visit(child)))
            return v
        core = CORES[node["core"]]
        vertices = [new() for _ in range(core.vertices)]
        for e, (u, v) in enumerate(core.edges):
            previous = vertices[u]
            for child in node["sides"][e]:
                split = new()
                edges.append((previous, split))
                edges.append((split, visit(child)))
                previous = split
            edges.append((previous, vertices[v]))
        for v, child in zip(core.sinks, node["sinks"]):
            edges.append((vertices[v], visit(child)))
        return vertices[0]

    root = visit(plan)
    return Graph(edges, leaves, next_vertex, root)


def leaf():
    return {"kind": "leaf"}


def tree(n: int) -> dict:
    assert n >= 1
    return leaf() if n == 1 else {"kind": "tree", "children": [leaf(), tree(n - 1)]}


def probe(core_index: int, count: int = 3) -> tuple[Graph, list[list[int]]]:
    core = CORES[core_index]
    plan = {
        "kind": "blob",
        "core": core_index,
        "sides": [[leaf() for _ in range(count)] for _ in core.edges],
        "sinks": [tree(count) for _ in core.sinks],
    }
    graph = build(plan)
    d = len(core.edges) + len(core.sinks)
    groups = [list(range(i * count, (i + 1) * count)) for i in range(d)]
    return graph, groups


def coefficient_table(core_index: int) -> dict:
    core = CORES[core_index]
    graph, groups = probe(core_index)
    triplets = displayed_triplets(graph)
    d = len(groups)

    def count(a, b, c):
        return sum(
            (min(x, y), max(x, y), z) in triplets
            for x, y, z in ((a, b, c), (a, c, b), (b, c, a))
        )

    two = [[0] * d for _ in range(d)]
    for i in range(len(core.edges)):
        for j in range(d):
            if i != j:
                two[i][j] = count(groups[i][0], groups[i][1], groups[j][0]) - 1
    triples = [
        (i, j, k, count(groups[i][0], groups[j][0], groups[k][0]) - 1)
        for i, j, k in combinations(range(d), 3)
    ]
    parallel = [
        (i, j)
        for i, j in combinations(range(len(core.edges)), 2)
        if core.edges[i] == core.edges[j]
    ]
    assert all(0 <= x <= 2 for row in two for x in row)
    assert all(0 <= q <= 2 for *_, q in triples)
    return {
        "name": core.name,
        "edge_sides": len(core.edges),
        "sink_sides": len(core.sinks),
        "two": two,
        "three": triples,
        "parallel": parallel,
    }


def weak_compositions(total: int, length: int):
    if length == 1:
        yield (total,)
        return
    for a in range(total + 1):
        for rest in weak_compositions(total - a, length - 1):
            yield (a,) + rest


def optimize(cap: int, level: int = 2) -> dict:
    if cap < 1:
        raise ValueError("at least one leaf is required")
    tables = [
        coefficient_table(i) for i, c in enumerate(CORES) if c.reticulations <= level
    ]
    excess = [0] * (cap + 1)
    witness = [None] * (cap + 1)
    witness[1] = {"kind": "leaf"}
    side = [[0] * (2 * cap + 1) for _ in range(cap + 1)]
    first = [[0] * (2 * cap + 1) for _ in range(cap + 1)]
    vectors = 0
    for n in range(1, cap + 1):
        if n >= 2:
            best = -1
            best_choice = None
            for a in range(1, n):
                score = excess[a] + excess[n - a]
                if score > best:
                    best = score
                    best_choice = {"kind": "tree", "sizes": [a, n - a]}
            for gi, t in enumerate(tables):
                m, s = t["edge_sides"], t["sink_sides"]
                d = m + s
                if n < s:
                    continue
                for base in weak_compositions(n - s, d):
                    sizes = base[:m] + tuple(a + 1 for a in base[m:])
                    if max(sizes) >= n:
                        continue
                    if any(sizes[i] + sizes[j] == 0 for i, j in t["parallel"]):
                        continue
                    vectors += 1
                    b = [
                        sum(t["two"][i][j] * sizes[j] for j in range(d))
                        for i in range(m)
                    ]
                    score = sum(side[sizes[i]][b[i]] for i in range(m))
                    score += sum(excess[a] for a in sizes[m:])
                    score += sum(
                        q * sizes[i] * sizes[j] * sizes[k] for i, j, k, q in t["three"]
                    )
                    if score > best:
                        best = score
                        best_choice = {
                            "kind": "blob",
                            "core": gi,
                            "sizes": sizes,
                            "B": b,
                        }
            excess[n] = best
            witness[n] = best_choice
        for b in range(2 * cap + 1):
            score, a = max(
                (excess[a] + side[n - a][b] + b * a * (n - a), a)
                for a in range(1, n + 1)
            )
            side[n][b] = score
            first[n][b] = a

    def reconstruct(n):
        choice = witness[n]
        if choice["kind"] == "leaf":
            return leaf()
        if choice["kind"] == "tree":
            return {
                "kind": "tree",
                "children": [reconstruct(a) for a in choice["sizes"]],
            }
        gi = choice["core"]
        m = len(CORES[gi].edges)
        sides = []
        for size, b in zip(choice["sizes"][:m], choice["B"]):
            parts = []
            while size:
                a = first[size][b]
                parts.append(reconstruct(a))
                size -= a
            sides.append(parts)
        return {
            "kind": "blob",
            "core": gi,
            "sides": sides,
            "sinks": [reconstruct(a) for a in choice["sizes"][m:]],
        }

    return {
        "excess": excess,
        "counts": [comb(n, 3) + excess[n] for n in range(cap + 1)],
        "witness": witness,
        "side": side,
        "first": first,
        "vectors": vectors,
        "reconstruct": reconstruct,
        "coefficients": tables,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("--level", type=int, choices=(1, 2), default=2)
    parser.add_argument(
        "--network",
        action="store_true",
        help="include a literal attaining directed graph",
    )
    args = parser.parse_args()
    result = optimize(args.leaves, args.level)
    output = {
        "level": args.level,
        "optimum_counts": result["counts"][1:],
        "excess_counts": result["excess"][1:],
        "size_vectors_evaluated": result["vectors"],
    }
    if args.network:
        graph = build(result["reconstruct"](args.leaves))
        output["network"] = {
            "root": graph.root,
            "vertices": graph.vertices,
            "edges": graph.edges,
            "leaves": graph.leaves,
        }
        output["network_validation"] = validate_graph(graph, args.level)
        output["direct_displayed_triplet_count"] = len(displayed_triplets(graph))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
