"""Compare labelled binary mixed networks by their bridge trees and fixed vertices."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path
import sys

from pair_count import pair_count


class Network:
    def __init__(self, data):
        self.labels = {vertex: taxon for taxon, vertex in data["leaves"].items()}
        if not self.labels or len(self.labels) != len(data["leaves"]):
            raise ValueError("Distinct vertices must carry the nonempty set of leaf labels")
        self.edges = tuple(map(tuple, data["edges"]))
        self.incident = defaultdict(list)
        for number, (a, b, directed) in enumerate(self.edges):
            if not isinstance(directed, bool):
                raise ValueError("The direction flag must be true or false")
            self.incident[a].append((number, b, 1 if directed else 0))
            self.incident[b].append((number, a, -1 if directed else 0))
        for leaf in self.labels:
            self.incident[leaf]
        if len(self.incident) == 1 and self.edges:
            raise ValueError("A singleton taxon cannot have an edge")
        if len(self.incident) > 1:
            if any(len(links) != (1 if v in self.labels else 3) for v, links in self.incident.items()):
                raise ValueError("The graph must be binary with exactly the specified leaves")


def bridge_ids(network):
    entered, low, bridges = {}, {}, set()
    for root in network.incident:
        if root in entered:
            continue
        entered[root] = low[root] = len(entered)
        stack = [(root, None, None, iter(network.incident[root]))]
        while stack:
            here, parent, parent_edge, iterator = stack[-1]
            step = next(iterator, None)
            if step is None:
                stack.pop()
                if parent is not None:
                    low[parent] = min(low[parent], low[here])
                    if low[here] > entered[parent]:
                        bridges.add(parent_edge)
                continue
            edge, other, _ = step
            if edge == parent_edge:
                continue
            if other in entered:
                low[here] = min(low[here], entered[other])
            else:
                entered[other] = low[other] = len(entered)
                stack.append((other, here, edge, iter(network.incident[other])))
    return bridges


def decompose(network):
    remaining = set(network.incident)
    bridges = bridge_ids(network)
    partition, interior = {}, []
    while remaining:
        head = remaining.pop()
        group = {head: []}
        pending = [head]
        while pending:
            here = pending.pop()
            partition[here] = len(interior)
            for step in network.incident[here]:
                edge, other, _ = step
                if edge in bridges:
                    continue
                group[here].append(step)
                if other in remaining:
                    remaining.remove(other)
                    pending.append(other)
                    group[other] = []
        interior.append(group)

    adjacent = [[] for _ in interior]
    for edge in bridges:
        a, b, directed = network.edges[edge]
        if directed:
            raise ValueError("Reticulation arcs cannot be bridges")
        av, bv = partition[a], partition[b]
        adjacent[av].append((bv, a))
        adjacent[bv].append((av, b))

    marked = {partition[v]: label for v, label in network.labels.items()}
    unlabelled_leaves = [i for i, links in enumerate(adjacent) if len(links) == 1 and i not in marked]
    if len(unlabelled_leaves) > 1:
        raise ValueError("A singly rooted network has at most one unlabelled leaf blob")
    names = {v: (1, label) for v, label in marked.items()}
    if unlabelled_leaves:
        names[unlabelled_leaves[0]] = (0, "")
    root = partition[min(network.labels, key=network.labels.__getitem__)]
    parents = {root: None}
    subtree_order = [root]
    for here in subtree_order:
        for outside, _ in adjacent[here]:
            if outside != parents[here]:
                parents[outside] = here
                subtree_order.append(outside)
    if len(subtree_order) != len(interior):
        raise ValueError("The input must be connected")
    children = {u: [] for u in subtree_order}
    for u in subtree_order[1:]:
        children[parents[u]].append(u)
    minima = {}
    for here in reversed(subtree_order):
        ranked = [minima[x] for x in children[here]]
        if here in names:
            ranked.append(names[here])
        minima[here] = min(ranked)
        children[here].sort(key=minima.__getitem__)

    canonical_order = [root]
    for here in canonical_order:
        canonical_order.extend(children[here])
    ids = {part: index for index, part in enumerate(canonical_order)}
    tree = tuple((names.get(here), tuple(ids[child] for child in children[here]))
                 for here in canonical_order)
    ordered_blobs = []
    for i in canonical_order:
        attached = defaultdict(list)
        for outside, port in adjacent[i]:
            attached[port].append(ids[outside])
        if i == root and not adjacent[i]:
            attached[next(iter(network.labels))].append(-1)
        ordered_blobs.append((interior[i], {v: tuple(sorted(tags)) for v, tags in attached.items()}))
    return tree, ordered_blobs


@dataclass
class Core:
    """Boundary colours, sparse ordered rows and the incidence of active markers."""

    frame: tuple
    colours: dict
    rows: dict
    links: dict


def freeze(graph, ports):
    """Record the locked table and project onto the unmarked vertices."""
    frame = set()
    links = defaultdict(list)
    rows = {}
    colours = {}
    for v, steps in graph.items():
        weights = defaultdict(lambda: [0, 0, 0])
        ties = set()
        for edge, w, direction in steps:
            if direction or edge not in ties:
                weights[w][direction] += 1  # outgoing at index 1, incoming at index -1
                if not direction:
                    ties.add(edge)
        if v in ports:
            for w, weight in weights.items():
                if w in ports:
                    frame.add((ports[v], ports[w], tuple(weight)))
            continue
        boundary = set()
        rows[v] = {}
        for w, weight in weights.items():
            if w in ports:
                boundary.add((ports[w], tuple(weight)))
                links[ports[w]].append(v)
            elif w != v:
                rows[v][w] = tuple(weight)
        colours[v] = (tuple(weights.get(v, (0, 0, 0))), frozenset(boundary))
    return Core((frozenset(ports.values()), frozenset(frame)), colours, rows, dict(links))


def schedule(core):
    """Expose each free row once, starting from the fixed boundary."""
    seen = set()
    queue = []
    plan = []

    def visit(marker, x, neighbours):
        fresh = tuple(y for y in neighbours if y not in seen)
        if len(fresh) > 2:
            raise ValueError("The anchored graph is not subcubic")
        if fresh:
            seen.update(fresh)
            queue.extend(fresh)
            plan.append((marker, x, fresh))

    for tag, adjacent in core.links.items():
        visit(True, tag, adjacent)
    for x in queue:
        visit(False, x, core.rows[x])
    if len(seen) != len(core.rows):
        raise ValueError("Every free component must meet the boundary")
    return plan


def python_count(left, right, decision):
    """Enumerate neighbour assignments in the order determined by the first graph."""
    left_keys, right_keys = [
        {v: (c.colours[v], tuple(sorted(row.values()))) for v, row in c.rows.items()}
        for c in (left, right)
    ]
    plan = schedule(left)
    count = 0
    mapping, used = {}, set()
    stack = [(0, (), ())]
    while stack:
        pos, added, images = stack.pop()
        if pos < 0:
            for u in added:
                used.remove(mapping.pop(u))
            continue
        if added:
            mapping.update(zip(added, images))
            used.update(images)
            stack.append((-1, added, ()))
            if any(weight != right.rows[mapping[u]].get(mapping[v])
                   for u in added for v, weight in left.rows[u].items() if v in mapping):
                continue
        if pos == len(plan):
            if decision:
                return 1
            count += 1
            continue
        marker, x, fresh = plan[pos]
        candidates = right.links[x] if marker else right.rows[mapping[x]]
        unused = [v for v in candidates if v not in used]
        if len(unused) != len(fresh):
            continue
        for trial in permutations(unused):
            if all(left_keys[u] == right_keys[w] for u, w in zip(fresh, trial)):
                stack.append((pos + 1, fresh, trial))
    return count


def paint(core, palette):
    """Replace each unordered support pair by a path through its two ordered darts."""
    vertices = list(core.rows)
    rank = {v: i for i, v in enumerate(vertices)}

    def colour(value):
        return palette.setdefault(value, len(palette))

    colours = [colour(("vertex", core.colours[v])) for v in vertices]
    edges = []
    for u, row in core.rows.items():
        for v, weight in row.items():
            if rank[u] < rank[v]:
                i = len(colours)
                edges.extend(((rank[u], i), (i, i + 1), (i + 1, rank[v])))
                colours.extend((colour(("dart", weight[:2])),
                                colour(("dart", core.rows[v][u][:2]))))
    return colours, edges


@lru_cache(maxsize=1)
def graph_type():
    try:
        from igraph import Graph
    except ImportError:
        return None
    return Graph


def bliss_count(left, right, decision):
    """Use BLISS on the coloured expansion and check the returned witness."""
    graph = graph_type()
    if graph is None:
        raise RuntimeError("Install igraph to select the bliss backend")
    palette = {}
    c, edges = paint(left, palette)
    d, target = paint(right, palette)
    if Counter(c) != Counter(d):
        return 0
    first, second = graph(n=len(c), edges=edges), graph(n=len(d), edges=target)
    match, mapping, _ = first.isomorphic_bliss(second, color1=c, color2=d, return_mapping_12=True)
    if not match:
        return 0
    end = {frozenset(e) for e in target}
    if (len(mapping) != len(c) or len(set(mapping)) != len(c)
            or any(k != d[mapping[i]] for i, k in enumerate(c))
            or {frozenset((mapping[u], mapping[v])) for u, v in edges} != end):
        raise ArithmeticError("Invalid coloured isomorphism witness")
    return 1 if decision else first.count_automorphisms(color=c)


def compare_blob(left, right, backend, decision=False):
    if (left.frame != right.frame or left.links.keys() != right.links.keys()
            or Counter(left.colours.values()) != Counter(right.colours.values())):
        return 0
    if not left.rows:
        return 1
    if backend == "auto":
        result = pair_count(left, right, decision, cutoff=28)
        if result is None:
            compare = bliss_count if graph_type() is not None else pair_count
            result = compare(left, right, decision)
    else:
        compare = {"bliss": bliss_count, "python": python_count, "pairs": pair_count}
        result = compare[backend](left, right, decision)
    if result and (result & (result - 1) or 2 * (result.bit_length() - 1) > len(left.rows)):
        raise ArithmeticError("Unexpected order for an anchored subcubic graph")
    return result


def count_isomorphisms(first, second, backend="auto", *, decision=False):
    """Return local factors or an empty list on failure. Decision mode uses unit factors."""
    if backend not in ("auto", "python", "pairs", "bliss"):
        raise ValueError("Unknown comparison backend")
    left_tree, left_blobs = decompose(first)
    right_tree, right_blobs = decompose(second)
    if left_tree != right_tree:
        return []
    factors = []
    for left, right in zip(left_blobs, right_blobs, strict=True):
        if len(left[0]) != len(right[0]):
            return []
        if len(left[0]) == 1 and not any(left[0].values()) and not any(right[0].values()):
            continue
        factor = compare_blob(freeze(*left), freeze(*right), backend, decision)
        if not factor:
            return []
        factors.append(factor)
    return factors or [1]


def exact_product(factors):
    if not factors:
        return 0
    current = factors
    while len(current) > 1:
        paired = [a * b for a, b in zip(current[::2], current[1::2])]
        if len(current) % 2:
            paired.append(current[-1])
        current = paired
    return current[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", nargs="?", type=Path)
    parser.add_argument("--backend", choices=("auto", "python", "pairs", "bliss"), default="auto")
    parser.add_argument("--decision", action="store_true", help="only decide existence")
    args = parser.parse_args()
    left = Network(json.loads(args.left.read_text()))
    right = Network(json.loads(args.right.read_text())) if args.right else left
    factors = count_isomorphisms(left, right, args.backend, decision=args.decision)
    if args.decision:
        print(json.dumps({"isomorphic": bool(factors)}))
        return
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(json.dumps({"isomorphic": bool(factors), "count": str(exact_product(factors)),
                      "nontrivial_blob_factors": [value for value in factors if value > 1]}, indent=2))


if __name__ == "__main__":
    main()
