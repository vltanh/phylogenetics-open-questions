"""Exact common displayed trees for rooted binary level-one networks.

Input JSON: {"networks": [{"root": "r", "edges": [[u,v],...],
 "leaves": {vertex: taxon,...}, "switch_costs": {reticulation: [c0,c1]}}]}.
The two parents of each reticulation are ordered lexicographically. Costs are
optional exact rational strings/numbers and may be signed. No dependencies.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, groupby


@dataclass(frozen=True)
class Block:
    label: str | None = None
    variable: tuple[int, str] | None = None
    frames: tuple = ()
    children: tuple[Block, ...] = ()


def mask(s):
    return min(7, s)


def join(a, b):
    if a == 0:
        return b
    if b == 0:
        return a
    if a == b:
        return a  # totalization; duplicate taxa are rejected at input
    union = mask(a) | mask(b)
    if union < 7:
        return union
    if a == 3 or b == 3:
        return 7
    if a == 5 or b == 5:
        return 8
    return 9


def frame_eval(frame, states):
    if isinstance(frame, int):
        return states[frame]
    return join(frame_eval(frame[0], states), frame_eval(frame[1], states))


def frame_realize(frame, trees):
    if isinstance(frame, int):
        return trees[frame]
    a, b = frame_realize(frame[0], trees), frame_realize(frame[1], trees)
    return tuple(sorted((a, b), key=repr))


def caterpillar(side, bottom=None):
    result = bottom
    for i in reversed(side):
        result = i if result is None else (i, result)
    return result


def pair(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return (a, b)


def parse_network(data, index=0):
    root = str(data["root"])
    edges = [(str(a), str(b)) for a, b in data["edges"]]
    leaves = {str(a): str(b) for a, b in data["leaves"].items()}
    if root in leaves and edges:
        raise ValueError("Only a singleton network can have a labelled root.")
    if len(set(edges)) != len(edges) or any(a == b for a, b in edges):
        raise ValueError("Networks must be simple directed graphs.")
    if len(set(leaves.values())) != len(leaves):
        raise ValueError("Taxon labels must be distinct.")
    vertices = {root, *leaves, *(v for e in edges for v in e)}
    out, inc, undirected = (
        {v: [] for v in vertices},
        {v: [] for v in vertices},
        {v: [] for v in vertices},
    )
    for a, b in edges:
        out[a].append(b)
        inc[b].append(a)
        undirected[a].append(b)
        undirected[b].append(a)
    for mapping in (out, inc, undirected):
        for values in mapping.values():
            values.sort()
    supplied = {str(v): values for v, values in data.get("switch_costs", {}).items()}
    if any(v not in inc or len(inc[v]) != 2 for v in supplied):
        raise ValueError("Costs require a reticulation in this network.")
    if len(vertices) == 1:
        if root not in leaves or edges:
            raise ValueError("Invalid singleton network.")
        return Block(label=leaves[root]), {}, (root, edges, leaves, out, inc)
    for v in vertices:
        degree = (len(inc[v]), len(out[v]))
        if v == root:
            if degree != (0, 2):
                raise ValueError("The root must have degrees (0,2).")
        elif v in leaves:
            if degree != (1, 0):
                raise ValueError("A leaf must have degrees (1,0).")
        elif degree not in ((1, 2), (2, 1)):
            raise ValueError("Internal vertices must have degrees (1,2) or (2,1).")
    remaining = {v: len(inc[v]) for v in vertices}
    todo = deque(v for v in vertices if not remaining[v])
    order = []
    while todo:
        v = todo.popleft()
        order.append(v)
        for w in out[v]:
            remaining[w] -= 1
            if remaining[w] == 0:
                todo.append(w)
    if len(order) != len(vertices) or order[0] != root:
        raise ValueError("The input must be a rooted DAG.")

    # Each DFS edge enters a stack until its vertex-biconnected block closes.
    discovered, low, edge_stack, blocks = {root: 0}, {root: 0}, [], []
    stack = [(root, None, iter(undirected[root]))]
    while stack:
        v, parent, adj = stack[-1]
        w = next(adj, None)
        if w is None:
            stack.pop()
            if parent is not None:
                low[parent] = min(low[parent], low[v])
                if low[v] >= discovered[parent]:
                    block = []
                    while True:
                        edge = edge_stack.pop()
                        block.append(edge)
                        if edge == (parent, v):
                            break
                    blocks.append(block)
            continue
        if w == parent:
            continue
        if w not in discovered:
            edge_stack.append((v, w))
            discovered[w] = low[w] = len(discovered)
            stack.append((w, v, iter(undirected[w])))
        elif discovered[w] < discovered[v]:
            edge_stack.append((v, w))
            low[v] = min(low[v], discovered[w])
    if len(discovered) != len(vertices):
        raise ValueError("Disconnected input.")
    cycle_at, in_cycle = {}, set()
    for block in blocks:
        if len(block) == 1:
            continue
        members = {v for e in block for v in e}
        deg = {v: 0 for v in members}
        for a, b in block:
            deg[a] += 1
            deg[b] += 1
        if len(block) != len(members) or any(d != 2 for d in deg.values()):
            raise ValueError("Input is not level-one: a block is not a cycle.")
        if members & in_cycle:
            raise ValueError("Cycles intersect.")
        in_cycle |= members
        sources = [v for v in members if not any(p in members for p in inc[v])]
        sinks = [v for v in members if sum(p in members for p in inc[v]) == 2]
        if len(sources) != 1 or len(sinks) != 1:
            raise ValueError("A gall must have one split and one reticulation.")
        cycle_at[sources[0]] = (members, sinks[0])

    costs = {}
    for r in order:
        if len(inc[r]) == 2:
            c = supplied.get(r, [0, 0])
            if not isinstance(c, (list, tuple)) or len(c) != 2:
                raise ValueError("Each switch needs two costs.")
            costs[(index, r)] = (Fraction(str(c[0])), Fraction(str(c[1])))
    # Edges between blocks point downwards in the tree obtained by contracting cycles.
    built = {}

    def take(v):
        if v not in built:
            raise ValueError("The block decomposition does not separate descendants.")
        return built.pop(v)

    for v in reversed(order):
        if v in leaves:
            built[v] = Block(label=leaves[v])
            continue
        if v not in cycle_at:
            if v in in_cycle:
                continue
            if len(out[v]) != 2:
                raise ValueError("Unexpected non-tree block root.")
            built[v] = Block(
                frames=((0, 1), (0, 1)), children=tuple(take(w) for w in out[v])
            )
            continue
        members, r = cycle_at[v]
        side_children, final_parents = [], []
        for first in out[v]:
            if first not in members:
                raise ValueError("Invalid gall source.")
            attached, w, prev = [], first, v
            while w != r:
                continuation = [z for z in out[w] if z in members]
                outside = [z for z in out[w] if z not in members]
                if len(continuation) != 1 or len(outside) != 1:
                    raise ValueError("Invalid gall side.")
                attached.append(outside[0])
                prev, w = w, continuation[0]
            side_children.append(attached)
            final_parents.append(prev)
        if len(out[r]) != 1 or out[r][0] in members:
            raise ValueError("Invalid gall bottom.")
        p, q = map(len, side_children)
        children = tuple(
            take(w) for w in side_children[0] + side_children[1] + [out[r][0]]
        )
        side0, side1, bottom = list(range(p)), list(range(p, p + q)), p + q
        retain0 = pair(caterpillar(side0, bottom), caterpillar(side1))
        retain1 = pair(caterpillar(side0), caterpillar(side1, bottom))
        # Align the variable with the documented lexicographic parent order.
        frames = (
            (retain0, retain1) if final_parents[0] == inc[r][0] else (retain1, retain0)
        )
        built[v] = Block(variable=(index, r), frames=frames, children=children)
    term = take(root)
    if built:
        raise ValueError("Unused vertices in block decomposition.")
    return term, costs, (root, edges, leaves, out, inc)


def compile_query(block, triple):
    if block.label is not None:
        state = (1 << triple.index(block.label)) if block.label in triple else 0
        return state, (None, state, state)
    child = [compile_query(c, triple) for c in block.children]
    occupied = 0
    for support, _ in child:
        if occupied & support:
            raise ValueError("Repeated query label in different child blocks.")
        occupied |= support
    full = [i for i, (support, _) in enumerate(child) if support == 7]
    if full:
        return occupied, child[full[0]][1]
    if any(expr[1] != expr[2] for _, expr in child):
        raise AssertionError("A restriction on at most two taxa cannot vary.")
    states = [expr[1] for _, expr in child]
    s, t = (frame_eval(f, states) for f in block.frames)
    return occupied, (block.variable if s != t else None, s, t)


class LCA:
    """Binary lifting on an explicitly supplied rooted tree."""

    def __init__(self, children, root=0):
        self.depth, parent = [0] * len(children), [root] * len(children)
        todo = [root]
        for v in todo:
            for w in children[v]:
                parent[w] = v
                self.depth[w] = self.depth[v] + 1
                todo.append(w)
        self.up = [parent]
        for _ in range(max(1, len(children).bit_length())):
            prev = self.up[-1]
            self.up.append([prev[prev[v]] for v in range(len(children))])

    def ancestor(self, v, distance):
        bit = 0
        while distance:
            if distance & 1:
                v = self.up[bit][v]
            distance >>= 1
            bit += 1
        return v

    def lca(self, a, b):
        if self.depth[a] < self.depth[b]:
            a, b = b, a
        a = self.ancestor(a, self.depth[a] - self.depth[b])
        if a == b:
            return a
        for parents in reversed(self.up):
            if parents[a] != parents[b]:
                a, b = parents[a], parents[b]
        return self.up[0][a]


def frame_lca(frame):
    children, ports = [], {}

    def visit(f):
        i = len(children)
        children.append([])
        if isinstance(f, int):
            ports[f] = i
        else:
            children[i] = [visit(f[0]), visit(f[1])]
        return i

    visit(frame)
    return LCA(children), ports


class QueryCompiler:
    """Locate the first separating block and query its two local frame trees.

    O(B log B) preprocessing and O(log B) per triple using binary lifting.
    `compile_query` is the independently coded recursive proof interpreter.
    """

    def __init__(self, term):
        self.nodes, self.children, self.leaf, self.port, self.frames = (
            [],
            [],
            {},
            {},
            {},
        )

        def visit(block):
            i = len(self.nodes)
            self.nodes.append(block)
            self.children.append([])
            if block.label is not None:
                self.leaf[block.label] = i
            else:
                self.children[i] = [visit(c) for c in block.children]
                self.port[i] = {v: j for j, v in enumerate(self.children[i])}
                self.frames[i] = [frame_lca(f) for f in block.frames]
            return i

        visit(term)
        self.lca = LCA(self.children)

    def query(self, triple):
        leaves = [self.leaf[x] for x in triple]
        block = self.lca.lca(self.lca.lca(leaves[0], leaves[1]), leaves[2])
        ports = [
            self.port[block][
                self.lca.ancestor(v, self.lca.depth[v] - self.lca.depth[block] - 1)
            ]
            for v in leaves
        ]
        if ports[0] == ports[1]:
            return (None, 7, 7)
        if ports[0] == ports[2]:
            return (None, 8, 8)
        if ports[1] == ports[2]:
            return (None, 9, 9)
        values = []
        for lca, ids in self.frames[block]:
            pair_depth = [
                lca.depth[lca.lca(ids[ports[a]], ids[ports[b]])]
                for a, b in ((0, 1), (0, 2), (1, 2))
            ]
            values.append(7 + pair_depth.index(max(pair_depth)))
        a, b = values
        return (self.nodes[block].variable if a != b else None, a, b)


def indicator(expr, state):
    var, a, b = expr
    x, y = int(a == state), int(b == state)
    return (None if x == y else var, x)


def postorder(block, select):
    """Each nonleaf record owns a fork in the selected frame."""
    todo = [(block, None)]
    records = []
    roots = []
    while todo:
        item, context = todo.pop()
        if item is None:
            right, left = roots.pop(), roots.pop()
            roots.append(len(records))
            records.append((None, context.variable, left, right))
        elif isinstance(item, Block):
            if item.label is not None:
                roots.append(len(records))
                records.append((item.label, None, None, None))
            else:
                todo.append((item.frames[select(item.variable)], item))
        elif isinstance(item, int):
            todo.append((context.children[item], None))
        else:
            todo.extend(((None, context), (item[1], context), (item[0], context)))
    assert roots == [len(records) - 1]
    return records


def realize(block, assignment):
    """Return a nested pair tree with each sibling pair ordered by its least taxon."""
    trees = []
    for label, _, left, right in postorder(block, lambda v: assignment.get(v, 0)):
        if label is not None:
            trees.append((label, label))
        else:
            a, x = trees[left]
            b, y = trees[right]
            trees.append((a, (x, y)) if a < b else (b, (y, x)))
    return trees[-1][1]


def leaf_order(records):
    return [label for label, _, _, _ in records if label is not None]


def interval_records(records, rank):
    """Key the contiguous clusters by first position and exclusive upper bound."""
    spans = []
    for label, owner, left, right in records:
        if label is not None:
            first = rank[label]
            end, size = first + 1, 1
        else:
            a, b, p = spans[left]
            c, d, q = spans[right]
            first, end, size = min(a, c), max(b, d), p + q
        spans.append((first, end, size))
        if end - first == size:
            yield (first, end), owner


def intervals(records, rank):
    return dict(interval_records(records, rank))


def grouped(trees, source):
    """Stable bucket passes by upper and lower endpoint, respectively."""
    rank = {label: i for i, label in enumerate(leaf_order(trees[source]))}
    records = [
        (key, i, mark)
        for i, tree in enumerate(trees)
        for key, mark in interval_records(tree, rank)
    ]
    for coordinate in (1, 0):
        buckets = [[] for _ in range(len(rank) + 1)]
        for row in records:
            buckets[row[0][coordinate]].append(row)
        records = [row for bucket in buckets for row in bucket]
    for key, rows in groupby(records, lambda r: r[0]):
        tables = [{} for _ in trees]
        for _, i, mark in rows:
            assert not tables[i]
            tables[i][key] = mark
        if tables[source]:
            yield key, tables


def extremes(term):
    return postorder(term, lambda _: 0), postorder(term, lambda _: 1)


def literal(key, zero, one):
    """The offset records membership at the all-zero switching."""
    x, y = key in zero, key in one
    if x == y:
        return None, int(x)
    owner = (zero if x else one)[key]
    assert owner is not None
    return owner, int(x)


def interval_pass(trees, source):
    rank = {label: i for i, label in enumerate(leaf_order(trees[source]))}
    return [intervals(t, rank) for t in trees]


def cluster_rows(parsed, active_first):
    first = extremes(parsed[0][0])
    for source in (0, 1):
        for key, tables in grouped(first, source):
            v, _ = literal(key, *tables)
            if v is not None:
                active_first.add(v)
    for i in range(1, len(parsed)):
        trees = first + extremes(parsed[i][0])
        for source in range(4):
            for key, tables in grouped(trees, source):
                yield (
                    literal(key, *tables[:2]),
                    literal(key, *tables[2:]),
                    {"network": i, "reference": source, "interval": key},
                )


def triple_rows(parsed, active_first):
    compilers = [QueryCompiler(p[0]) for p in parsed]
    for triple in combinations(sorted(parsed[0][2][2].values()), 3):
        exprs = [compiler.query(triple) for compiler in compilers]
        if exprs[0][0] is not None:
            active_first.add(exprs[0][0])
        for i in range(1, len(exprs)):
            for state in range(10):
                yield (
                    indicator(exprs[0], state),
                    indicator(exprs[i], state),
                    {"network": i, "taxa": triple, "state": state},
                )


def restrict_graph(parsed, fixed):
    """Keep the chosen incoming arcs at forced galls and suppress unary vertices."""
    root, edges, leaves, _, inc = parsed
    children = {v: [] for v in inc}
    parents = dict.fromkeys(inc, 0)
    for a, b in edges:
        if b in fixed and inc[b][fixed[b]] != a:
            continue
        children[a].append(b)
        parents[b] += 1
    remaining = parents.copy()
    order = [root]
    for v in order:
        for w in children[v]:
            remaining[w] -= 1
            if not remaining[w]:
                order.append(w)
    assert len(order) == len(inc)
    target = {}
    arcs = []
    for v in reversed(order):
        if parents[v] <= 1 and len(children[v]) == 1:
            target[v] = target[children[v][0]]
        else:
            target[v] = v
            arcs.extend([v, target[w]] for w in children[v])
    return {"root": target[root], "edges": arcs, "leaves": leaves}


def solve(data, method="clusters"):
    nets = data["networks"]
    if not nets:
        raise ValueError("At least one network is required.")
    parsed = [parse_network(n, i) for i, n in enumerate(nets)]
    taxa = set(parsed[0][2][2].values())
    if any(set(p[2][2].values()) != taxa for p in parsed):
        raise ValueError("All networks must have the same taxon set.")
    costs = {v: c for _, cc, _ in parsed for v, c in cc.items()}
    if method not in {"clusters", "triples"}:
        raise ValueError("Choose clusters or triples.")
    rows = cluster_rows if method == "clusters" else triple_rows
    adjacency = defaultdict(list)
    active_first, equation_count = set(), 0
    for (a, x), (b, y), metadata in rows(parsed, active_first):
        parity = x ^ y
        adjacency[a].append((b, parity, metadata))
        adjacency[b].append((a, parity, metadata))
        equation_count += 1
    components, potential = [], {}
    starts = [None, *costs]
    for start in starts:
        if start in potential:
            continue
        component, parent, queue = [], {start: None}, deque([start])
        potential[start] = 0
        while queue:
            u = queue.popleft()
            component.append(u)
            for v, parity, meta in adjacency[u]:
                p = potential[u] ^ parity
                if v not in potential:
                    potential[v] = p
                    parent[v] = (u, parity, meta)
                    queue.append(v)
                elif potential[v] != p:

                    def path(x, parent=parent):
                        result = []
                        while parent.get(x) is not None:
                            prev, edge_parity, edge_meta = parent[x]
                            result.append(
                                {"u": prev, "v": x, "parity": edge_parity, **edge_meta}
                            )
                            x = prev
                        return result[::-1]

                    walk = (
                        path(u)
                        + [{"u": u, "v": v, "parity": parity, **meta}]
                        + [
                            {**edge, "u": edge["v"], "v": edge["u"]}
                            for edge in reversed(path(v))
                        ]
                    )
                    return {
                        "compatible": False,
                        "obstruction": walk,
                        "reason": "A closed constraint walk has odd parity.",
                        "equations": equation_count,
                    }
        components.append(component)
    assignment, total_cost, free_visible = {}, Fraction(0), 0
    fixed_switches = [{} for _ in nets]
    for component in components:
        values = [
            sum(
                (costs[v][potential[v] ^ z] for v in component if v is not None),
                Fraction(0),
            )
            for z in (0, 1)
        ]
        anchored = None in component
        z = potential[None] if anchored else int(values[1] < values[0])
        if not anchored and any(v in active_first for v in component):
            free_visible += 1
        total_cost += values[z]
        for v in component:
            if v is not None:
                assignment[v] = potential[v] ^ z
                if anchored:
                    fixed_switches[v[0]][v[1]] = assignment[v]
    selected = [postorder(p[0], lambda v: assignment.get(v, 0)) for p in parsed]
    rank = {label: i for i, label in enumerate(leaf_order(selected[0]))}
    keys = intervals(selected[0], rank).keys()
    if any(intervals(t, rank).keys() != keys for t in selected[1:]):
        raise AssertionError("Recovered trees differ.")
    switchings = [{} for _ in nets]
    for (i, name), value in assignment.items():
        switchings[i][name] = value
    return {
        "compatible": True,
        "common_tree": realize(parsed[0][0], assignment),
        "common_tree_count": 1 << free_visible,
        "minimum_total_switch_cost": str(total_cost),
        "switchings": switchings,
        "fixed_switches": fixed_switches,
        "common_network": restrict_graph(parsed[0][2], fixed_switches[0]),
        "equations": equation_count,
        "free_visible_components": free_visible,
        "variables": len(costs),
        "taxa": len(taxa),
    }


def encode_tree(tree):
    """Print a nested pair tree without recursive JSON traversal."""
    stack = [tree]
    output = []
    while stack:
        element = stack.pop()
        if isinstance(element, str):
            output.append(json.dumps(element))
        elif isinstance(element, tuple):
            stack.extend((None, element[1], False, element[0], True))
        else:
            output.append({None: "]", False: ",", True: "["}[element])
    return "".join(output)


def result_json(result):
    if not result["compatible"]:
        return json.dumps(result)
    data = result.copy()
    tree = encode_tree(data.pop("common_tree"))
    return json.dumps(data)[:-1] + ', "common_tree": ' + tree + "}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", nargs="?", default="-", help="JSON path, or - for stdin")
    p.add_argument("--method", default="clusters", choices=["clusters", "triples"])
    args = p.parse_args()
    import sys

    with open(args.input) if args.input != "-" else sys.stdin as f:
        data = json.load(f, parse_float=Fraction)
    print(result_json(solve(data, args.method)))


if __name__ == "__main__":
    main()
