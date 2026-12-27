"""Independent tests using literal semidirected graphs and simple treks."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reconstruct import (adjacent, cycle_label, five_profiles, four_sets,
                         panel_tables, reconstruct, repair, split_label)


def edge(u, v):
    return tuple(sorted((u, v)))


def walk_circle(adjacency, start):
    result = [start]
    previous, current = start, min(adjacency[start])
    while current != start:
        result.append(current)
        neighbor = next(v for v in adjacency[current] if v != previous)
        previous, current = current, neighbor
    return result


def reach(adj, u, blocked=(), removed=()):
    seen = {u}
    stack = [u]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen and edge(v, w) not in blocked and w not in removed:
                seen.add(w)
                stack.append(w)
    return seen


def bridges(edges):
    adj = adjacent(edges)
    return {duo for duo in edges if duo[1] not in reach(adj, duo[0], {duo})}


def literal_label(edges, hybrid_arcs, quartet):
    """Extract the reduced label by enumerating admissible up-down paths."""
    adj = adjacent(edges)
    included = set()

    def visit(path, target, down):
        if path[-1] == target:
            included.update(edge(a, b) for a, b in zip(path[:-1], path[1:], strict=True))
            return
        for there in adj[path[-1]]:
            if there in path or (down and (there, path[-1]) in hybrid_arcs):
                continue
            visit(path + (there,), target, down or (path[-1], there) in hybrid_arcs)

    for u, v in combinations(quartet, 2):
        visit((u,), v, False)
    restricted = adjacent(included)
    cuts = bridges(included)
    group = set(quartet)
    split = set()
    for u, v in cuts:
        side = reach(restricted, u, {edge(u, v)}) & group
        if len(side) == 2:
            split.add(split_label(quartet, side))
    if split:
        assert len(split) == 1
        return split.pop()

    cyclic = adjacent(included - cuts)
    unseen = set(cyclic)
    while unseen:
        order = walk_circle(cyclic, min(unseen))
        unseen.difference_update(order)
        cycle_edges = {edge(u, v) for u, v in zip(order, order[1:] + order[:1], strict=True)}
        selected = [reach(restricted, port, cycle_edges) & group for port in order]
        selected = [side for side in selected if side]
        if len(selected) == 4:
            assert all(len(side) == 1 for side in selected)
            return cycle_label(quartet, [side.pop() for side in selected])
    raise AssertionError("No reduced quartet label")


def profiles(taxa, edges, marks):
    return {q: literal_label(edges, marks, q) for q in combinations(taxa, 4)}


def trees(n):
    collection = [{edge(-1, i) for i in range(3)}]
    for leaf in range(3, n):
        next_collection = []
        for topology in collection:
            for u, v in topology:
                vertex = -(leaf - 1)
                next_collection.append((topology - {edge(u, v)}) |
                                       {edge(u, vertex), edge(v, vertex), edge(leaf, vertex)})
        collection = next_collection
    return collection


def rings(ports, hybrid, first_vertex=-1):
    """Ring with terminal blocks of sizes one or two and one hybrid mark."""
    size = len(ports)
    nodes = tuple(first_vertex - j for j in range(size))
    labels = {edge(a, b) for a, b in zip(nodes, nodes[1:] + nodes[:1], strict=True)}
    next_vertex = min(nodes) - 1
    for node, block in zip(nodes, ports, strict=True):
        if len(block) == 1:
            labels.add(edge(node, block[0]))
        else:
            labels.update({edge(node, next_vertex), edge(next_vertex, block[0]), edge(next_vertex, block[1])})
            next_vertex -= 1
    marks = {(nodes[(hybrid - 1) % size], nodes[hybrid]), (nodes[(hybrid + 1) % size], nodes[hybrid])}
    return labels, marks


def circles(items):
    # Generate by cyclic adjacency sets independently of the reconstruction table.
    from itertools import permutations

    seen = set()
    for p in permutations(items):
        key = frozenset(frozenset((p[i], p[(i + 1) % len(p)])) for i in range(len(p)))
        if key not in seen:
            seen.add(key)
            yield p


def canonical(taxa, edges, marks):
    """Label-preserving signature, leaving length-four cycles unmarked."""
    adj = adjacent(edges)
    cuts = bridges(edges)
    cycle_adj = adjacent(edges - cuts)
    components = {}
    for vertex in adj:
        if vertex in components:
            continue
        component = reach(adj, vertex, cuts)
        for member in component:
            components[member] = min(component)
    groups = defaultdict(set)
    for v, c in components.items():
        groups[c].add(v)
    external = defaultdict(dict)
    for u, v in cuts:
        external[components[u]][components[v]] = u
        external[components[v]][components[u]] = v
    hybrids = {v for _, v in marks}

    def signature(v, parent):
        members = groups[v]
        if len(members) == 1:
            label = next(iter(members))
            if label in taxa:
                return ("L", label)
            return ("T", tuple(sorted(signature(w, v) for w in external[v] if w != parent)))
        root_port = external[v][parent]
        order = walk_circle(cycle_adj, root_port)
        at_port = {port: w for w, port in external[v].items() if w != parent}
        child_values = [(port in hybrids and len(order) > 4, signature(at_port[port], v))
                        for port in order[1:]]
        return ("C", root_port in hybrids and len(order) > 4,
                min(tuple(child_values), tuple(reversed(child_values))))

    anchor = min(taxa)
    return signature(next(iter(external[anchor])), anchor)


def compare_network(taxa, original, marks, clean, errors=0, erasures=0):
    result = reconstruct(taxa, clean, errors, erasures)
    obtained = canonical(set(taxa), {edge(a, b) for a, b in result.edges}, set(result.hybrid_arcs))
    assert obtained == canonical(set(taxa), original, marks)


def check_five():
    five = tuple(range(5))
    literal = [(tree, set()) for tree in trees(5)]
    literal.extend(rings(tuple((i,) for i in circle), h)
                   for circle in circles(five) for h in range(5))
    for pair in combinations(five, 2):
        ports = (pair,) + tuple((i,) for i in five if i not in pair)
        literal.extend(rings(circle, h) for circle in circles(ports) for h in range(4))
    assert len(literal) == 195
    seen = set()
    omission_tables = [dict() for _ in five]
    signatures = set()
    for edges, marks in literal:
        signature = canonical(set(five), edges, marks)
        signatures.add(signature)
        full = profiles(five, edges, marks)
        profile = tuple(full[q] for q in four_sets(five))
        seen.add(profile)
        for anchor, response in enumerate(profile):
            key = profile[:anchor] + profile[anchor + 1:]
            assert omission_tables[anchor].setdefault(key, response) == response
            corrupted = {q: value for q, value in full.items() if q != four_sets(five)[anchor]}
            assert repair(five, corrupted, 0, 1) == full
        compare_network(five, edges, marks, full)
    assert len(seen) == len(signatures) == 105 and seen == set(five_profiles())
    assert all(len(table) == 105 for table in omission_tables)
    assert tuple(omission_tables) == tuple(panel_tables())
    return len(literal)


def replace_terminal(edges, terminal, port):
    neighbor = next(v if u == terminal else u for u, v in edges if terminal in (u, v))
    edges.remove(edge(terminal, neighbor))
    edges.add(edge(port, neighbor))


def two_cycles():
    # Two cycles joined by a rootable bridge, each marked at an external port.
    first, a = rings(((0,), (1,), (2,), (10,), (11,)), 1)
    second, b = rings(((3,), (4,), (5,), (6,), (12,)), 1, first_vertex=-10)
    # Leave 11 as a labelled leaf. Connect the former pendant edges of 10 and 12.
    replace_terminal(first, 10, -14)
    second.remove(edge(-14, 12))
    return first | second, a | b


def sample_cases():
    yield tuple(range(6)), trees(6)[42], set()
    yield tuple(range(6)), *rings(((0,), (1, 2), (3,), (4,), (5,)), 1)
    yield tuple(range(6)), *rings(((0,), (1,), (2,), (3,), (4,), (5,)), 5)
    yield tuple(range(8)), *rings(((0,), (1,), (2, 3), (4,), (5,), (6, 7)), 2)
    large_edges, marks = two_cycles()
    yield tuple(range(7)) + (11,), large_edges, marks


def check_corrections():
    rng = random.Random(20419)
    trials = 0
    for taxa, edges, marks in sample_cases():
        full = profiles(taxa, edges, marks)
        supports = tuple(full)
        compare_network(taxa, edges, marks, full)
        for errors in range((len(taxa) - 4) // 2 + 1):
            erasures = len(taxa) - 4 - 2 * errors
            for _ in range(40):
                chosen = rng.sample(supports, errors + erasures)
                observed = full.copy()
                for q in chosen[:errors]:
                    observed[q] = rng.choice(tuple(i for i in range(6) if i != full[q]))
                for q in chosen[errors:]:
                    del observed[q]
                assert repair(taxa, observed, errors, erasures) == full
                compare_network(taxa, edges, marks, observed, errors, erasures)
                trials += 1
    return trials


def nni_pair(n):
    networks = []
    for branch_pair in ((0, 1), (0, 2)):
        first, last = -1, -2
        simple = {edge(first, last)}
        simple.update(edge(first, x) if x in branch_pair else edge(last, x) for x in range(3))
        previous = last
        for leaf in range(3, n - 1):
            v = -leaf
            simple.add(edge(previous, v))
            simple.add(edge(v, leaf))
            previous = v
        simple.add(edge(previous, n - 1))
        networks.append(simple)
    return networks


def check_sharpness_and_triangle():
    for n in range(4, 11):
        a, b = [profiles(tuple(range(n)), edges, set()) for edges in nni_pair(n)]
        changed = [q for q in a if a[q] != b[q]]
        assert len(changed) == n - 3
        assert all(set(q[:3]) == {0, 1, 2} for q in changed)

    # Replace the middle vertex of a five-leaf tree by a single triangle.
    tree = {edge(-3, -2), edge(-3, -1), edge(-3, 4),
            edge(-2, 0), edge(-2, 1), edge(-1, 2), edge(-1, 3)}
    triangle = tree - {edge(-3, -2), edge(-3, -1), edge(-3, 4)}
    triangle |= {edge(-4, -5), edge(-4, -6), edge(-5, -6), edge(-4, -2),
                 edge(-5, -1), edge(-6, 4)}
    five = tuple(range(5))
    assert profiles(five, tree, set()) == profiles(five, triangle, {(-4, -6), (-5, -6)})


if __name__ == "__main__":
    enumerated = check_five()
    trials = check_corrections()
    check_sharpness_and_triangle()
    print(f"Checked all {enumerated} literal directed five-leaf networks, 105 reduced profiles and every anchor.")
    print(f"Reconstructed {trials} mixtures of substitutions and erasures, including two cycles connected by a bridge.")
    print("Verified sharp tree NNI witnesses and triangle-contraction invariance.")
