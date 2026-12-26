"""Reconstruct level-two and level-three semi-directed networks from exact restrictions."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations, product
from pathlib import Path
import json


def edge(a, b, directed=False):
    if directed or a < b:
        return a, b, directed
    return b, a, directed


def neighbors(edges):
    graph = defaultdict(list)
    for e in edges:
        a, b, _ = e
        graph[a].append((b, e))
        graph[b].append((a, e))
    return graph


def components_and_links(edges):
    graph = neighbors(edges)
    entered, low, links = {}, {}, set()

    def dfs(vertex, parent_edge=None):
        entered[vertex] = low[vertex] = len(entered)
        for other, e in graph[vertex]:
            if e == parent_edge:
                continue
            if other not in entered:
                dfs(other, e)
                if low[other] > entered[vertex]:
                    links.add(e)
                low[vertex] = min(low[vertex], low[other])
            else:
                low[vertex] = min(low[vertex], entered[other])

    for vertex in graph:
        if vertex not in entered:
            dfs(vertex)

    groups = []
    unused = set(graph)
    while unused:
        head = unused.pop()
        group = {head}
        stack = [head]
        while stack:
            vertex = stack.pop()
            for other, e in graph[vertex]:
                if other in unused and e not in links:
                    group.add(other)
                    unused.remove(other)
                    stack.append(other)
        boundary = [e for vertex in group for other, e in graph[vertex] if other not in group]
        groups.append((group, boundary))
    return groups, links


def simplify(edges, leaf_vertices):
    edges = set(edges)
    while True:
        # After parallel arcs coalesce, the surviving link is undirected:
        # its old head is no longer a reticulation and can be suppressed.
        indegree = Counter(b for _, b, directed in edges if directed)
        edges = {edge(a, b, directed and indegree[b] == 2) for a, b, directed in edges}
        graph = neighbors(edges)
        removable = None
        for vertex, incidents in graph.items():
            if vertex in leaf_vertices or len(incidents) != 2:
                continue
            (a, first), (b, second) = incidents
            direction1 = 0 if not first[2] else (1 if first[0] == a else -1)
            direction2 = 0 if not second[2] else (1 if second[0] == vertex else -1)
            if direction1 * direction2 == -1:
                continue
            removable = vertex, a, b, first, second, direction1 + direction2
            break
        if removable is not None:
            _, a, b, first, second, direction = removable
            edges.difference_update((first, second))
            if a != b:
                edges.add(edge(b, a, True) if direction < 0 else edge(a, b, direction > 0))
            continue
        groups, _ = components_and_links(edges)
        blob = next((group for group, boundary in groups if len(group) > 1 and len(boundary) == 2), None)
        if blob is None:
            return frozenset(edges)
        target = min(blob)
        edges = {edge(target if a in blob else a, target if b in blob else b, d)
                 for a, b, d in edges if not (a in blob and b in blob)}


@dataclass(frozen=True)
class Network:
    leaves: dict
    edges: frozenset

    @classmethod
    def load(cls, block):
        return cls(block["leaves"],
                   frozenset(edge(a, b, directed) for a, b, directed in block["edges"]))

    def dump(self):
        return {"leaves": self.leaves, "edges": sorted(self.edges)}

    def reticulation_count(self):
        indegree = Counter(b for _, b, directed in self.edges if directed)
        return sum(value >= 2 for value in indegree.values())

    def restricted(self, labels):
        kept = {name: self.leaves[name] for name in labels}
        graph = neighbors(self.edges)
        summed = set()

        def collect(current, target, seen, path, descended):
            if current == target:
                summed.update(path)
                return
            for other, e in graph[current]:
                if other in seen:
                    continue
                is_forward = e[2] and e[0] == current
                is_backward = e[2] and e[0] == other
                if is_backward and descended:
                    continue
                seen.add(other)
                path.append(e)
                collect(other, target, seen, path, descended or is_forward)
                path.pop()
                seen.remove(other)

        for a, b in combinations(kept.values(), 2):
            collect(a, b, {a}, [], False)
        return Network(kept, simplify(summed, set(kept.values())))

    def insert(self, at, label):
        a, b, directed = at
        new = max(max(x, y) for x, y, _ in self.edges) + 1
        result = self.edges - {at} | {edge(a, new), edge(new, b, directed), edge(new, new + 1)}
        return Network(self.leaves | {label: new + 1}, frozenset(result))

    def signature(self):
        """Canonicalize a bounded-size k-net, refining labeled vertex colors first."""
        graph = neighbors(self.edges)
        names = {vertex: label for label, vertex in self.leaves.items()}
        states = {v: (0, names[v]) if v in names else (1, "") for v in graph}

        def colors(values):
            ids = {value: i for i, value in enumerate(sorted(set(values.values())))}
            return {v: ids[code] for v, code in values.items()}

        partition = colors(states)
        while True:
            refined = {v: (c, tuple(sorted(
                ((0 if not e[2] else 1 if e[0] == v else 2), partition[w])
                for w, e in graph[v]))) for v, c in partition.items()}
            update = colors(refined)
            if update == partition:
                break
            partition = update
        groups = defaultdict(list)
        for v, c in partition.items():
            groups[c].append(v)

        def encode(order):
            renaming = {v: i for i, v in enumerate(v for part in order for v in part)}
            return tuple(sorted(edge(renaming[a], renaming[b], d) for a, b, d in self.edges))

        ordered_groups = [groups[k] for k in sorted(groups)]
        return tuple(sorted(self.leaves)), min(encode(order) for order in product(*map(permutations, ordered_groups)))


class Query:
    def __init__(self, taxa, size, oracle):
        self.taxa = tuple(sorted(taxa))
        self.size = min(size, len(self.taxa))
        self.oracle = oracle
        self.cache = {}
        self.simulations = 0

    def __call__(self, leaves):
        needed = frozenset(leaves)
        if len(needed) > self.size or len(needed) < 2:
            raise ValueError("Oracle requests must use between two and q labels")
        if len(needed) < self.size:
            additional = (x for x in self.taxa if x not in needed)
            whole = needed | {next(additional) for _ in range(self.size - len(needed))}
        else:
            whole = needed
        if whole not in self.cache:
            self.cache[whole] = self.oracle(whole)
        known = self.cache[whole]
        return known if needed == whole else known.restricted(needed)

    def candidate_signature(self, graph, labels):
        self.simulations += 1
        return graph.restricted(labels).signature()


def reconstruct_enumerated(labels, query, size):
    labels = tuple(sorted(labels))
    if len(labels) <= size:
        return query(labels)
    if size == 4:
        anchor, *other_labels = labels
        triples = ((anchor, *pair) for pair in combinations(other_labels, 2))
    else:
        triples = combinations(labels, 3)
    seed = max((query(triple) for triple in triples),
               key=Network.reticulation_count)
    prefix = set(seed.leaves)
    known = seed
    for label in labels:
        if label in prefix:
            continue
        prefix.add(label)
        if len(prefix) < size:
            known = query(prefix)
            continue
        choices = [known.insert(e, label) for e in sorted(known.edges)]
        others = tuple(sorted(prefix - {label}))
        while len(choices) >= 2:
            a, b = choices.pop(), choices.pop()
            for sample in combinations(others, size - 1):
                request = sample + (label,)
                expected_a = query.candidate_signature(a, request)
                expected_b = query.candidate_signature(b, request)
                if expected_a != expected_b:
                    actual = query(request).signature()
                    if expected_a == actual:
                        choices.append(a)
                    if expected_b == actual:
                        choices.append(b)
                    break
            else:
                choices.append(a)
        if not choices:
            raise ValueError("The query answers are incompatible with the promised class")
        known = choices[0]
    return known


def reconstruct_from_blob_tree(tree, query, size, solve=None):
    """Replace each internal vertex of a supplied blob tree with the inferred piece."""
    solve = solve or reconstruct_simple
    if len(tree.leaves) <= size:
        return query(tree.leaves)
    graph = neighbors(tree.edges)
    leaf_at = {vertex: label for label, vertex in tree.leaves.items()}
    vertex_for = {label: i for i, label in enumerate(sorted(tree.leaves))}
    used = len(vertex_for)
    attachments = {}
    result = set()

    def representative(start, parent):
        if start in leaf_at:
            return leaf_at[start]
        choices = (representative(w, start) for w, _ in graph[start] if w != parent)
        return min(choices)

    for vertex in graph:
        if vertex in leaf_at:
            label = leaf_at[vertex]
            for target, _ in graph[vertex]:
                attachments[vertex, target] = vertex_for[label]
            continue
        branches = {representative(target, vertex): target for target, _ in graph[vertex]}
        piece = solve(branches, query, size)
        interior = set(neighbors(piece.edges)) - set(piece.leaves.values())
        mapping = {v: used + i for i, v in enumerate(sorted(interior))}
        used += len(interior)
        for a, b, d in piece.edges:
            if a in interior and b in interior:
                result.add(edge(mapping[a], mapping[b], d))
        for label, leaf in piece.leaves.items():
            (port, section), = neighbors(piece.edges)[leaf]
            if section[2]:
                raise ValueError("A piece has a directed pendant bridge")
            attachments[vertex, branches[label]] = mapping[port]

    for a, b, _ in tree.edges:
        result.add(edge(attachments[a, b], attachments[b, a]))
    return Network(vertex_for, frozenset(result))


def internal(net):
    leaves = set(net.leaves.values())
    return sorted(e for e in net.edges if not leaves.intersection(e[:2]))


def split(query, a, b, c, d):
    """Test ab|cd using the bridges of one padded quarnet."""
    net = query((a, b, c, d))
    graph = neighbors(net.edges)
    for stop in components_and_links(net.edges)[1]:
        todo = [net.leaves[a]]
        seen = set()
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(w for w, e in graph[v] if e != stop)
        if net.leaves[b] in seen and net.leaves[c] not in seen and net.leaves[d] not in seen:
            return True
    return False


def small_view(labels, query, size):
    """Resolve a bounded set by its bridge splits and simple pieces."""
    names = sorted(labels)
    if len(names) <= size:
        return query(names)
    if len(names) > size + 1:
        raise ValueError("The seed probe exceeds its size bound")
    full = frozenset(names)
    root, *tail = names
    clades = {full - {root}} | {frozenset([x]) for x in names}
    for n in range(2, len(names) - 1):
        for face in combinations(tail, n):
            a, *left = face
            opposite = full.difference(face) - {root}
            if all(split(query, root, x, a, y) for x in opposite for y in left):
                clades.add(frozenset(face))
    nodes = sorted(clades, key=lambda c: (len(c), sorted(c)))
    index = {c: i for i, c in enumerate(nodes)}
    links = {edge(index[full - {root}], index[frozenset([root])])}
    for subset in nodes:
        if root not in subset and len(subset) < len(tail):
            parent = next(s for s in nodes if subset < s)
            links.add(edge(index[subset], index[parent]))
    topology = Network({x: index[frozenset([x])] for x in names}, frozenset(links))
    return reconstruct_from_blob_tree(topology, query, size, reconstruct_enumerated)


def sides(net):
    """A nonempty edge side is a maximal path through ordinary leaf parents."""
    graph = neighbors(net.edges)
    core = neighbors(internal(net))
    sinks = {b for _, b, d in net.edges if d}
    terminal, ordinary = set(), {}
    for taxon, leaf in net.leaves.items():
        (v, _), = graph[leaf]
        if v in sinks:
            terminal.add(taxon)
        else:
            ordinary[v] = taxon
    todo = set(ordinary)
    chains = []
    while todo:
        u, v, first = min((w, v, e) for v in todo for w, e in core[v] if w not in ordinary)
        names, links = [], [first]
        while v in todo:
            todo.remove(v)
            names.append(ordinary[v])
            (w, e), = (item for item in core[v] if item[0] != u)
            links.append(e)
            u, v = v, w
        chains.append((names, links))
    return terminal, chains


def guards(net, edges, masses):
    """Pin every occupied side and the directions flanking each weighted median."""
    terminal, chains = sides(net)
    keep = set(terminal)
    for names, links in chains:
        keep.update((names[0], names[-1]))
        sequence = list(zip([None] + names, links))
        weights = [masses.get(a, 0) + int(e in edges) for a, e in sequence]
        total = sum(weights)
        if total:
            for i, weight in enumerate(weights):
                total -= 2 * weight
                if total <= 0:
                    keep.update(names[max(0, i-1):i+1])
                    break
    keep.update(sorted(net.leaves)[:3])
    return keep


def locate(net, x, keep, edges, branches, query, size):
    """Group locations by the labelled insertion seen on the guards."""
    views = {}
    requests = set(keep) | {x}
    for route in sorted(branches):
        if route in keep:
            continue
        view = net.restricted(keep | {route})
        leaves = dict(view.leaves)
        leaves[x] = leaves.pop(route)
        view = Network(leaves, view.edges)
        views.setdefault(view.signature(), (view, set(), set()))[2].add(route)
    for at in sorted(edges):
        view = net.insert(at, x).restricted(requests)
        views.setdefault(view.signature(), (view, set(), set()))[1].add(at)
    if len(views) == 1:
        return next(iter(views.values()))[1:]
    if len(requests) <= size:
        return views[query(requests).signature()][1:]
    choices = list(views.values())
    while len(choices) > 1:
        first = choices[0][0]
        second = choices[1][0]
        for sample in combinations(sorted(keep), size - 1):
            request = sample + (x,)
            left = query.candidate_signature(first, request)
            right = query.candidate_signature(second, request)
            if left != right:
                observed = query(request).signature()
                choices = [group for group in choices
                           if query.candidate_signature(group[0], request) == observed]
                break
        else:
            raise ValueError("Distinct views have identical query tables")
    if not choices:
        raise ValueError("No surviving location for the observed probe")
    return choices[0][1:]


def reconstruct_simple(labels, query, size):
    """Find a full-rank seed, then locate each new leaf by guarded insertion."""
    labels = sorted(labels)
    if len(labels) <= size:
        return query(labels)
    seed = set(labels[:3])
    known = query(seed)
    while known.reticulation_count() < size - 2:
        for label in labels:
            if label not in seed:
                test = small_view(seed | {label}, query, size)
                if test.reticulation_count() > known.reticulation_count():
                    seed.add(label)
                    known = test
                    break
        else:
            break
    for label in labels:
        if label in seed:
            continue
        moves = set(internal(known))
        while len(moves) > 1:
            keep = guards(known, moves, {})
            smaller, _ = locate(known, label, keep, moves, {}, query, size)
            if len(smaller) > len(moves)//2:
                # Symmetric empty sides may represent the same insertion.
                smaller = {min(smaller)}
            moves = smaller
        known = known.insert(min(moves), label)
    return known



class Prefix:
    """Tree and simple pieces computed solely from the reconstructed prefix."""

    def __init__(self, net, x, query, size):
        self.net, self.x, self.query, self.size = net, x, query, size
        groups, links = components_and_links(net.edges)
        self.nodes = [vertices for vertices, _ in groups]
        block = {z: i for i, vs in enumerate(self.nodes) for z in vs}
        self.leaf = {block[z]: a for a, z in net.leaves.items()}
        self.link = {}
        self.tree = defaultdict(set)
        for a, b, _ in links:
            u, v = block[a], block[b]
            self.tree[u].add(v)
            self.tree[v].add(u)
            self.link[u, v], self.link[v, u] = (a, b), (b, a)
        self.arms, self.reps, self.pieces = {}, {}, {}
        for u in self.tree:
            for v in self.tree[u]:
                group = self.arm(u, v)
                self.arms[u, v] = group
                self.reps[u, v] = min(self.leaf[w] for w in group if w in self.leaf)
        for u, vs in self.tree.items():
            if u not in self.leaf:
                inside = self.nodes[u]
                body = {e for e in net.edges if e[0] in inside and e[1] in inside}
                body.update(edge(*self.link[u, v]) for v in vs)
                names = {self.reps[u, v]: self.link[u, v][1] for v in vs}
                self.pieces[u] = Network(names, frozenset(body))
        self.states = {}

    def arm(self, u, v):
        nodes, stack = {v}, [(u, v)]
        while stack:
            prev, curr = stack.pop()
            for more in self.tree[curr] - {prev}:
                nodes.add(more)
                stack.append((curr, more))
        return nodes

    def behind(self, u, v):
        """Does x point towards u, allowing a strong edge?"""
        if v in self.leaf:
            return True
        a = self.reps[v, u]
        piece = self.pieces[v]
        graph = neighbors(piece.edges)
        retics = {head for _, head, arc in piece.edges if arc}
        rest = sorted(set(piece.leaves) - {a})
        required = {b for b in rest if graph[piece.leaves[b]][0][0] in retics}
        required.update(rest[:2])
        return all(split(self.query, a, self.x, rest[0], b) for b in sorted(required - {rest[0]}))

    def test(self, u, v):
        if (u, v) not in self.states:
            a, b = self.behind(u, v), self.behind(v, u)
            status = ("strong" if a else "weak") if a == b else (u if a else v)
            self.states[u, v] = self.states[v, u] = status
        return self.states[u, v]

    def graft(self, remove, boundary):
        """Glue the recovered simple piece to surviving external endpoints."""
        outside = {self.reps[u, v]: self.link[u, v][1] for u, v in boundary}
        part = reconstruct_simple(set(outside) | {self.x}, self.query, self.size)
        rename = {part.leaves[a]: v for a, v in outside.items()}
        fresh = max(neighbors(self.net.edges)) + 1
        for v in sorted(set(neighbors(part.edges)) - set(rename)):
            rename[v] = fresh
            fresh += 1
        result = {edge(rename[u], rename[v], d) for u, v, d in part.edges}
        result.update(self.net.edges - remove)
        return Network(self.net.leaves | {self.x: rename[part.leaves[self.x]]}, frozenset(result))

    def promote(self, start):
        changed, boundary, stack = {start}, [], [start]
        while stack:
            u = stack.pop()
            for v in sorted(self.tree[u] - changed):
                if self.test(u, v) == "weak":
                    stack.append(v)
                    changed.add(v)
                else:
                    boundary.append((u, v))
        gone = set().union(*(self.nodes[u] for u in changed))
        cut = {e for e in self.net.edges if e[0] in gone or e[1] in gone}
        return self.graft(cut, boundary)

    def strong(self, u, v):
        return self.graft({edge(*self.link[u, v])}, [(u, v), (v, u)])

    def atoms(self):
        for u, vs in self.tree.items():
            for v in vs:
                if u < v:
                    yield ("strong", u, v)
            if u in self.pieces:
                yield ("promote", u)
                for e in internal(self.pieces[u]):
                    yield ("insert", u, e)

    def sector(self, u, v, live):
        arm = self.arms[u, v]
        bridge = ("strong", min(u, v), max(u, v))
        return {atom for atom in live if atom[1] in arm or atom == bridge}

    def centroid(self, live):
        u = min(self.tree)
        while True:
            v = next((v for v in sorted(self.tree[u])
                      if 2*len(self.sector(u, v, live)) > len(live)), None)
            if v is None:
                return (u,)
            if 2*len(self.sector(v, u, live)) > len(live):
                return (u, v)
            u = v

    def refine(self, live):
        centre = self.centroid(live)
        u = centre[0]
        if len(centre) == 2:
            v = centre[1]
            state = self.test(u, v)
            if state == "strong":
                return {("strong", min(u, v), max(u, v))}
            if state == "weak":
                return {("promote", u)}
            return live - self.sector(state, v if u == state else u, live)
        piece = self.pieces[u]
        sectors = {self.reps[u, v]: self.sector(u, v, live) for v in self.tree[u]}
        moves = {a[2] for a in live if a[0] == "insert" and a[1] == u}
        masses = {name: len(part) for name, part in sectors.items() if part}
        keep = (guards(piece, moves, masses) if piece.reticulation_count()
                else set(piece.leaves))
        for v in sorted(self.tree[u]):
            name = self.reps[u, v]
            if name not in keep:
                continue
            state = self.test(u, v)
            if state == "strong":
                return {("strong", min(u, v), max(u, v))}
            if state == "weak":
                return {("promote", u)}
            if state == v:
                return sectors[name]
        seed = next(trio for trio in combinations(sorted(keep), 3)
                    if piece.restricted(trio).reticulation_count() == piece.reticulation_count())
        if self.query((*seed, self.x)).reticulation_count() > piece.reticulation_count():
            return {("promote", u)}
        options, routes = locate(piece, self.x, keep, moves, masses, self.query, self.size)
        smaller = set().union(*(sectors[a] for a in routes))
        smaller.update(("insert", u, move) for move in options)
        if len(smaller)*2 > len(live) and not routes:
            return {min(smaller)}
        return smaller

    def extend(self):
        live = set(self.atoms())
        while len(live) > 1:
            smaller = self.refine(live)
            if not smaller or 2*len(smaller) > len(live):
                raise ValueError("No balanced search outcome")
            live = smaller
        action, u, *args = live.pop()
        if action == "strong":
            return self.strong(u, args[0])
        if action == "promote":
            return self.promote(u)
        return self.net.insert(args[0], self.x)


def reconstruct(labels, query, size):
    """Recover a full network from exact oracle answers in an arbitrary fixed order."""
    order = tuple(labels)
    known = query(order[:size])
    for x in order[size:]:
        known = Prefix(known, x, query, size).extend()
    return known



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.case.read_text())
        level = data["level"]
        if level not in (2, 3):
            raise ValueError("The executable supports levels two and three")
        size = level + 2
        if "source" in data:
            source = Network.load(data["source"])
            lookup = source.restricted
            taxa = source.leaves
        else:
            records = [Network.load(row) for row in data["oracle_records"]]
            by_keys = {frozenset(row.leaves): row for row in records}
            lookup = by_keys.__getitem__
            taxa = data["taxa"]
        query = Query(taxa, size, lookup)
        tree = reconstruct(sorted(taxa), query, size)
    except (ValueError, OSError, KeyError) as exc:
        parser.error(str(exc))
    print(json.dumps({"network": tree.dump(), "queries": len(query.cache),
                      "simulated_subnetworks": query.simulations}, indent=2))


if __name__ == "__main__":
    main()
