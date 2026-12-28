"""Approximate binary Hamming Steiner trees using compatible splits and a flow LP.

HiGHS proposes a solution. Rational reconstruction and primal and dual
checks certify optimality before the rounding steps.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
import sys

import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def hamming(a, b):
    return (a ^ b).bit_count()


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def skeleton(rows, active):
    """Take a maximal conflict matching and expand each compatible split."""
    sets = {b: frozenset(i for i, r in enumerate(rows) if r & b)
            for b in bits(active)}
    removed = 0
    for a, b in combinations(sets, 2):
        if removed & (a | b):
            continue
        x, y = sets[a], sets[b]
        if x & y and x - y and y - x:
            removed |= a | b
    tree = nx.Graph()
    tree.add_node(0)
    for b, y in sets.items():
        if removed & b:
            continue
        parent = sum(a for a, x in sets.items() if not a & removed and
                     (y < x or (x == y and a < b)))
        tree.add_edge(parent, parent | b, bit=b)
    assert nx.is_tree(tree)
    assert all((r & ~removed) in tree for r in rows)
    return removed, tree


def grid(tree, removed, rows):
    """Return the product edges, their horizontal coordinates and demands."""
    labels = sorted({r & removed for r in rows})
    edges = []
    for x in tree:
        edges.extend(((x, a), (x, b), 0) for a, b in combinations(labels, 2))
    for x, y in tree.edges:
        edges.extend(((x, a), (y, a), x ^ y) for a in labels)
    demands = [(r & ~removed, r & removed) for r in rows]
    return edges, demands


class Constraints:
    """Sparse rows for a family of linear constraints."""

    def __init__(self):
        self.row = []
        self.col = []
        self.data = []
        self.rhs = []

    def add(self, pairs, rhs):
        for i, coefficient in pairs:
            self.row.append(len(self.rhs))
            self.col.append(i)
            self.data.append(coefficient)
        self.rhs.append(rhs)

    def matrix(self, width):
        return coo_matrix((self.data, (self.row, self.col)),
                          shape=(len(self.rhs), width)).tocsr()


def certify(res, eq, ub, obj):
    """Check rational feasibility and equality of primal and dual objectives."""
    for limit in [100, 10000, 1000000]:
        def exact(values):
            return [F(float(x)).limit_denominator(limit) for x in values]

        x = exact(res.x)
        y = exact(res.ineqlin.marginals)
        z = exact(res.eqlin.marginals)
        if min(x) < 0 or max(y) > 0:
            continue
        reduced = list(obj)
        feasible = True
        dual = F(0)
        for rows, multipliers in [(ub, y), (eq, z)]:
            slack = list(rows.rhs)
            for i, j, a in zip(rows.row, rows.col, rows.data):
                if x[j]:
                    slack[i] -= a * x[j]
                if multipliers[i]:
                    reduced[j] -= a * multipliers[i]
            if (rows is eq and any(slack)) or min(slack) < 0:
                feasible = False
                break
            dual += sum(a*b for a, b in zip(rows.rhs, multipliers) if a and b)
        primal = sum(a*b for a, b in zip(obj, x) if a)
        if feasible and min(reduced) >= 0 and primal == dual:
            return x, primal
    raise ArithmeticError("could not certify the flow optimum with rational arithmetic")


def flow_lp(edges, terminals):
    """Use independent unit flows for each unordered terminal pair."""
    n = len(edges)
    eq, ub = Constraints(), Constraints()
    horizontal = defaultdict(list)
    price = []
    for i, ((_, a), (_, b), axis) in enumerate(edges):
        if axis:
            horizontal[axis].append(i)
        price.append(1 if axis else hamming(a, b))
    for indices in horizontal.values():
        ub.add([(i, -1) for i in indices], -1)
    columns = n
    for start, stop in combinations(terminals, 2):
        out = defaultdict(list)
        for i, (u, v, _) in enumerate(edges):
            k = columns + 2*i
            out[u].extend([(k, 1), (k+1, -1)])
            out[v].extend([(k+1, 1), (k, -1)])
            ub.add([(k, 1), (k+1, 1), (i, -1)], 0)
        for vertex, terms in out.items():
            eq.add(terms, (vertex == start) - (vertex == stop))
        for axis, indices in horizontal.items():
            if not (start[0] ^ stop[0]) & axis:
                # Total traffic over an off-path cut is at most twice its excess.
                ub.add([(columns + 2*i + j, 1) for i in indices for j in (0, 1)]
                       + [(i, -2) for i in indices], -2)
        columns += 2*n
    obj = price + [0] * (columns - n)
    res = linprog(obj, A_ub=ub.matrix(columns), b_ub=ub.rhs,
                  A_eq=eq.matrix(columns), b_eq=eq.rhs, method="highs")
    if not res.success:
        raise ArithmeticError(res.message)
    x, value = certify(res, eq, ub, obj)
    caps = x[:n]
    dropped = sum(b for b, indices in horizontal.items()
                  if sum(caps[i] for i in indices) >= F(5, 4))
    return caps, dropped, value - len(horizontal)


def residual(edges, caps, dropped):
    """Identify all states whose residual labels agree."""
    def project(state):
        x, a = state
        return (x & dropped) | a

    labels = sorted({project(state) for u, v, _ in edges for state in (u, v)})
    weights = defaultdict(F)
    for (u, v, _), cap in zip(edges, caps):
        x, y = sorted((project(u), project(v)))
        if x != y and cap > 0:
            weights[x, y] += cap
    return labels, weights


def ball_partition(labels, weights, scale):
    """Derandomize the choice of radius and first covering centre."""
    def trial(r):
        balls = {x: {c for c in labels if hamming(c, x) <= r} for x in labels}
        cost = {(a, b): w * len(balls[a] ^ balls[b]) / len(balls[a] | balls[b])
                for (a, b), w in weights.items()}
        return sum(cost.values()), r, balls, cost

    value, r, balls, cost = min(trial(i) for i in range(scale-1, 2*scale-1))
    current = set(labels)
    parts = []
    while current:
        def change(c):
            delta = 0
            for (a, b), w in weights.items():
                if a not in current or b not in current:
                    continue
                x, y = c in balls[a], c in balls[b]
                if x or y:
                    delta += w * (x != y) - cost[a, b]
            return delta

        candidates = (c for c in labels if any(c in balls[x] for x in current))
        centre = min(candidates, key=lambda c: (change(c), c))
        assert change(centre) <= 0
        assigned = frozenset(x for x in current if centre in balls[x])
        current.difference_update(assigned)
        parts.append(assigned)
    assert max(hamming(min(p), x) for p in parts for x in p) <= 2*r
    return parts, value


def hierarchy(labels, weights):
    """Refine the partitions from coarse to fine."""
    root = frozenset(labels)
    if len(root) == 1:
        return root, []
    diameter = max(hamming(x, y) for x, y in combinations(labels, 2))
    scales = [1]
    while scales[-1] - 1 < diameter:
        scales.append(2 * scales[-1])
    current = [root]
    links = []
    bound = 0
    for scale in reversed(scales):
        pieces, value = ball_partition(labels, weights, scale)
        bound += scale * value
        fine = []
        for parent in current:
            for part in pieces:
                child = parent & part
                if child:
                    fine.append(child)
                    if child != parent:
                        links.append((parent, child))
        current = fine
    mass = sum(w * hamming(*p) for p, w in weights.items())
    assert bound <= mass * sum(F(1, i) for i in range(1, len(labels)+1))
    assert all(len(piece) == 1 for piece in current)
    return root, links


def ports(tree, rows, removed, dropped):
    """A port belongs to each endpoint of a retained edge, or to a terminal."""
    bags = defaultdict(list)
    kept = []
    fixed = {}
    for x, y in tree.edges:
        if not (x ^ y) & dropped:
            u, v = x & ~dropped, y & ~dropped
            port = len(kept)
            kept.append((u, v))
            bags[u].append(port)
            bags[v].append(port)
    for i, r in enumerate(rows):
        port = len(kept) + i
        bags[r & ~(removed | dropped)].append(port)
        fixed[port] = r & (removed | dropped)
    return bags, kept, fixed


def least_side(bags, fixed, child):
    """Inclusion-minimal source side minimizing the mixed-bag count."""
    graph = nx.DiGraph()
    large = len(bags) + 1
    for v, incident in bags.items():
        a, b = ("in", v), ("out", v)
        graph.add_edge(a, b, capacity=1)
        for port in incident:
            graph.add_edge(port, a, capacity=large)
            graph.add_edge(b, port, capacity=large)
    src, sink = "src", "sink"
    graph.add_nodes_from([src, sink])
    for port, label in fixed.items():
        if label in child:
            graph.add_edge(src, port, capacity=large)
        else:
            graph.add_edge(port, sink, capacity=large)
    residual_graph = nx.algorithms.flow.preflow_push(graph, src, sink)
    reach = {src}
    todo = [src]
    while todo:
        for v, data in residual_graph[todo.pop()].items():
            if v not in reach and data["flow"] < data["capacity"]:
                reach.add(v)
                todo.append(v)
    return {i for i in reach if isinstance(i, int)}, residual_graph.graph["flow_value"]


def realize(rows, bags, kept, fixed, root, links, weights):
    position = dict.fromkeys(range(len(kept) + len(rows)), root)
    desired = len(kept)
    for parent, child in links:
        source, cost = least_side(bags, fixed, child)
        cut = sum(w for (x, y), w in weights.items() if (x in child) != (y in child))
        assert cost <= 2 * cut
        desired += cost * hamming(min(parent), min(child))
        for port in source:
            assert position[port] == parent
            position[port] = child
    assert all(position[p] == frozenset({x}) for p, x in fixed.items())
    cube = nx.Graph()
    cube.add_nodes_from(rows)

    def connect(x, y):
        for b in bits(x ^ y):
            cube.add_edge(x, x ^ b)
            x ^= b

    for i, (x, y) in enumerate(kept):
        a = min(position[i])
        connect(x | a, y | a)
    for v, incident in bags.items():
        here = {position[i] for i in incident}
        for parent, child in links:
            if any(x <= child for x in here) and any(not x <= child for x in here):
                connect(v | min(parent), v | min(child))
    assert nx.is_connected(cube)
    assert cube.number_of_edges() <= desired
    return list(nx.bfs_edges(cube, rows[0]))


def solve(rows):
    """Return unit edges and diagnostic data for a sorted list of integers."""
    if len(rows) == 1:
        return [], {"lp": 0, "dropped": 0, "labels": 1, "removed": 0}
    origin = rows[0]
    rows = [w ^ origin for w in rows]
    active = 0
    for w in rows:
        active |= w
    removed, tree = skeleton(rows, active)
    edges, requests = grid(tree, removed, rows)
    caps, dropped, lp = flow_lp(edges, requests)
    labels, weights = residual(edges, caps, dropped)
    bags, kept, fixed = ports(tree, rows, removed, dropped)
    root, links = hierarchy(labels, weights)
    answer = realize(rows, bags, kept, fixed, root, links, weights)
    return [(x ^ origin, y ^ origin) for x, y in answer], dict(
        lp=lp, dropped=dropped.bit_count(), labels=len(labels), removed=removed.bit_count())


def general_tree(taxa):
    if not taxa or any(not isinstance(x, str) or len(x) != len(taxa[0])
                       or set(x) - {"0", "1"} for x in taxa):
        raise ValueError("expected a nonempty list of equal-length binary strings")
    width = len(taxa[0])
    edges, info = solve(sorted({int(x or "0", 2) for x in taxa}))
    fmt = f"0{width}b"
    return [(format(x, fmt), format(y, fmt)) for x, y in edges], info


if __name__ == "__main__":
    taxa = json.load(sys.stdin)
    edges, info = general_tree(taxa)
    print(json.dumps({"taxa": taxa, "edges": edges, "diagnostics": info}, default=str))
