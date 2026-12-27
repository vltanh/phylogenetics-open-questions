"""Root a normalized semi-directed network at a specified outgroup."""

from argparse import ArgumentParser
from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path

from mixed_graph import Network, components_and_links, edge, neighbors, simplify


@dataclass(frozen=True)
class Rooted:
    root: int
    leaves: dict
    arcs: frozenset

    @classmethod
    def load(cls, data):
        return cls(data["root"], data["leaves"], frozenset(map(tuple, data["arcs"])))

    def dump(self):
        return {"root": self.root, "leaves": self.leaves, "arcs": sorted(self.arcs)}

    def rooted_restriction(self, labels):
        """Use LSA-to-leaf paths and suppress subdivisions and parallel arcs."""
        kept = {x: self.leaves[x] for x in labels}
        parents, children = rooted_neighbors(self.arcs)
        remaining = {v: len(parents[v]) for v in children}
        queue = deque([self.root])
        order, dominators = [], {}
        while queue:
            v = queue.popleft()
            order.append(v)
            common = set.intersection(*(dominators[u] for u in parents[v])) if parents[v] else set()
            dominators[v] = {v} | common
            for w in children[v]:
                remaining[w] -= 1
                if remaining[w] == 0:
                    queue.append(w)
        shared = set.intersection(*(dominators[v] for v in kept.values()))
        lsa = next(v for v in reversed(order) if v in shared)
        below = reachable(lsa, children)
        ancestors = set().union(*(reachable(v, parents) for v in kept.values()))
        present = below & ancestors
        arcs = {(a, b) for a, b in self.arcs if a in present and b in present}
        while True:
            parents, children = rooted_neighbors(arcs)
            chain = next((v for v in children if len(parents[v]) == len(children[v]) == 1), None)
            if chain is not None:
                (a,), (b,) = parents[chain], children[chain]
                arcs.difference_update(((a, chain), (chain, b)))
                arcs.add((a, b))
                continue
            if len(children[lsa]) == 1:
                (child,) = children[lsa]
                arcs.remove((lsa, child))
                lsa = child
                continue
            return Rooted(lsa, kept, frozenset(arcs))

    def add_outgroup(self, label):
        fresh = max(max(a, b) for a, b in self.arcs) + 1
        return Rooted(fresh, self.leaves | {label: fresh + 1},
                      self.arcs | {(fresh, self.root), (fresh, fresh + 1)})

    def normalized(self):
        parents, _ = rooted_neighbors(self.arcs)
        edges = {edge(a, b, len(parents[b]) == 2) for a, b in self.arcs}
        return Network(self.leaves, simplify(edges, set(self.leaves.values())))


def rooted_neighbors(arcs):
    parents, children = defaultdict(set), defaultdict(set)
    for a, b in arcs:
        parents[b].add(a)
        children[a].add(b)
        parents[a]
        children[b]
    return parents, children


def reachable(vertex, graph):
    seen = {vertex}
    stack = [vertex]
    while stack:
        for w in graph[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return seen


def components(network):
    incident = neighbors(network.edges)
    undirected = {v: {w for w, e in entries if not e[2]}
                  for v, entries in incident.items()}
    retics = {b for _, b, directed in network.edges if directed}
    todo = set(incident)
    groups = []
    while todo:
        vertices = reachable(min(todo), undirected)
        roots = vertices & retics
        if len(roots) > 1:
            raise ValueError("A source tree cannot contain two reticulations")
        groups.append((vertices, next(iter(roots), None)))
        todo.difference_update(vertices)
    return undirected, groups


def rootable_taxa(network):
    _, groups = components(network)
    (source,) = (vertices for vertices, root in groups if root is None)
    return sorted(x for x, v in network.leaves.items() if v in source)


def from_outgroup(network, label):
    if label not in rootable_taxa(network):
        raise ValueError("The specified outgroup is outside the source tree")
    x = network.leaves[label]
    undirected, groups = components(network)
    (old_root,) = undirected[x]
    arcs = {(a, b) for a, b, directed in network.edges if directed}
    for _, entry in groups:
        start = old_root if entry is None else entry
        covered = {start, x}
        todo = [start]
        while todo:
            v = todo.pop()
            for w in undirected[v]:
                if w not in covered:
                    arcs.add((v, w))
                    todo.append(w)
                    covered.add(w)
    return Rooted(old_root, {name: v for name, v in network.leaves.items() if name != label},
                  frozenset(arcs))


def local_outgroup_candidates(network, level):
    labels = set(network.leaves)
    if len(labels) < 3:
        return rootable_taxa(network)
    q = min(len(labels), max(3, level + 1))
    candidates = set(labels)
    for group in combinations(sorted(labels), q):
        if not candidates.intersection(group):
            continue
        restricted = network.restricted(group)
        candidates.difference_update(set(group) - set(rootable_taxa(restricted)))
    return sorted(candidates)


def lost_cluster(tree):
    """Descendants of the unique redundant diamond, or the empty set."""
    groups, _ = components_and_links({edge(a, b, True) for a, b in tree.arcs})
    hidden = [(g, cuts) for g, cuts in groups if len(g) > 1 and len(cuts) == 2
              and tree.root not in g]
    if not hidden:
        return frozenset()
    if len(hidden) != 1:
        raise ValueError("Multiple redundant blocks")
    (group, cuts), = hidden
    if len(group) != 4:
        raise ValueError("Expected a diamond")
    exit_vertex, = (b for a, b, _ in cuts if a in group)
    below = reachable(exit_vertex, rooted_neighbors(tree.arcs)[1])
    return frozenset(a for a, v in tree.leaves.items() if v in below)


def restore_diamond(tree, cluster):
    if not cluster:
        return tree
    _, children = rooted_neighbors(tree.arcs)
    hits = []
    for a, b in tree.arcs:
        below = reachable(b, children)
        if {x for x, v in tree.leaves.items() if v in below} == cluster:
            hits.append((a, b))
    if len(hits) != 1:
        raise ValueError("Expected one edge with the recovered leaf set")
    (a, b), = hits
    start = max(children) + 1
    h, p, u, v = range(start, start + 4)
    diamond = {(a, h), (h, p), (h, u), (p, u), (p, v), (u, v), (v, b)}
    return Rooted(tree.root, tree.leaves, (tree.arcs - {(a, b)}) | diamond)


def decode_cluster(labels, observations):
    """Invert loss traces (ordered inside-outside pairs) at distinct deletions."""
    if len(observations) != 2:
        raise ValueError("Expected distinct probe labels")
    t = min(set(labels) - observations.keys())
    pairs = set()
    for y, lost in observations.items():
        pairs.update((u, v) for u in lost for v in set(labels) - lost - {y})
    row = {v for u, v in pairs if u == t}
    if row:
        return frozenset(set(labels) - row)
    return frozenset(u for u, v in pairs if v == t)


def ordinary_cards(anchored, outgroup):
    """Lift the anchored deletion family of a simple rooted piece at level k ≤ 3.

    Keys are deleted ingroup labels. The rooted piece must have at least
    max(4, k+2) labels and a reticulation. The input is a realized family.
    """
    labels = set(anchored)
    if outgroup in labels or len(labels) < 4:
        raise ValueError("Expected at least four ingroup labels")
    for x, net in anchored.items():
        if set(net.leaves) != (labels - {x}) | {outgroup}:
            raise ValueError("Inconsistent card labels")
    visible = {x: from_outgroup(net, outgroup) for x, net in anchored.items()}
    probes = sorted(x for x, net in anchored.items() if net.reticulation_count() > 0)
    if len(probes) < 2:
        raise ValueError("Missing reticulate probes")
    result = {y: visible[y] for y in probes}
    for x in labels - result.keys():
        rest = labels - {x}
        observations = {y: lost_cluster(visible[y].rooted_restriction(rest - {y}))
                        for y in probes[:2]}
        result[x] = restore_diamond(visible[x], decode_cluster(rest, observations))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    parser.add_argument("--cards", action="store_true",
                        help="Lift realized marked deletions of a simple piece")
    args = parser.parse_args()
    data = json.loads(args.example.read_text())
    if args.cards:
        cards = {x: Network.load(net) for x, net in data["cards"].items()}
        ordinary = ordinary_cards(cards, data["outgroup"])
        result = {x: {"loss": sorted(lost_cluster(net)), "ordinary": net.dump()}
                  for x, net in sorted(ordinary.items())}
        print(json.dumps(result, indent=2))
        return
    network = Network.load(data["network"])
    taxa = rootable_taxa(network)
    result = {"rootable_taxa": taxa,
              "local_rootable_taxa": local_outgroup_candidates(network, data["level"])}
    if taxa and len(network.leaves) >= 3:
        result["rooted_without_first_outgroup"] = from_outgroup(network, taxa[0]).dump()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
