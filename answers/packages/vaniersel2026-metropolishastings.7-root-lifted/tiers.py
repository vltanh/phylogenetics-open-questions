"""Eliminate rooted parallel arcs by tail transfers without changing the tier."""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True)
class Network:
    root: int
    leaves: dict
    arcs: tuple

    @classmethod
    def load(cls, data):
        return cls(data["root"], data["leaves"], tuple(map(tuple, data["arcs"])))

    def dump(self):
        return {"root": self.root, "leaves": self.leaves, "arcs": sorted(self.arcs)}

    def incident(self):
        parents, children = defaultdict(list), defaultdict(list)
        for tail, head in self.arcs:
            parents[head].append(tail)
            children[tail].append(head)
            parents[tail]
            children[head]
        return parents, children

    def validate(self):
        parents, children = self.incident()
        leaf_vertices = set(self.leaves.values())
        if not leaf_vertices or self.root in leaf_vertices:
            raise ValueError("Expected labelled leaves distinct from the root")
        if len(leaf_vertices) != len(self.leaves):
            raise ValueError("Leaf labels must refer to distinct vertices")
        for v in parents:
            indegree, outdegree = len(parents[v]), len(children[v])
            allowed = {(0, 1)} if v == self.root else {(1, 0)} if v in leaf_vertices else {(1, 2), (2, 1)}
            if (indegree, outdegree) not in allowed:
                raise ValueError(f"Invalid degree at {v}")
        if self.root not in parents or not leaf_vertices <= parents.keys():
            raise ValueError("The root and labelled leaves must be present")
        unresolved = {v: len(incoming) for v, incoming in parents.items()}
        fifo = deque([self.root])
        while fifo:
            for nxt in children[fifo.popleft()]:
                unresolved[nxt] -= 1
                if unresolved[nxt] == 0:
                    fifo.append(nxt)
        if any(unresolved.values()):
            raise ValueError("The transfers must preserve acyclicity")
        return sum(len(row) == 2 for row in parents.values())

    def tail_transfer(self, donor, recipient):
        """Regraft the deleted tail on an arc surviving donor suppression."""
        u, v = donor
        parents, children = self.incident()
        if len(children[u]) != 2 or len(parents[u]) != 1:
            raise ValueError("The moving tail must be a tree vertex")
        (parent,) = parents[u]
        remaining = children[u].copy()
        remaining.remove(v)
        (child,) = remaining
        updated = list(self.arcs)
        for arc in (donor, (parent, u), (u, child)):
            updated.remove(arc)
        updated.append((parent, child))
        updated.remove(recipient)
        a, b = recipient
        fresh = max(parents) + 1
        updated.extend(((a, fresh), (fresh, b), (fresh, v)))
        result = Network(self.root, self.leaves, tuple(updated))
        result.validate()
        return result

    def project(self):
        """Use the Linz–Wicke convention, retaining pairs and the special loop."""
        parents, children = self.incident()
        (t,) = children[self.root]
        if not children[t]:
            return ()
        a, b = children[t]
        edges = []
        for u, v in self.arcs:
            if u in (self.root, t):
                continue
            edges.append(mixed_edge(u, v, len(parents[v]) == 2))
        if len(parents[a]) == 2:
            edges.append((b, a, True))
        elif len(parents[b]) == 2:
            edges.append((a, b, True))
        else:
            edges.append(mixed_edge(a, b, False))
        return tuple(edges)

    def parallel(self):
        return tuple(sorted(e for e, copies in Counter(self.arcs).items() if copies == 2))


def mixed_edge(a, b, directed):
    return (a, b, directed) if directed or a <= b else (b, a, directed)


def repair(network):
    """Return the successive rooted partners of the projected repair walk."""
    r = network.validate()
    if len(network.leaves) == 1 and r == 1:
        raise ValueError("The one-leaf, one-reticulation tier has no simple rooted partner")
    walk = [network]
    while pairs := network.parallel():
        parents, children = network.incident()
        (top,) = children[network.root]
        local = next((arc for arc in pairs if arc[0] != top), None)
        if local is None:
            donor_tail = next(v for v in sorted(children) if v != top and len(children[v]) == 2)
            (parent,) = parents[donor_tail]
            first, second = children[donor_tail]
            # At most one of two distinct choices would leave a parallel arc.
            donor_head = second if (parent, second) in network.arcs else first
            local = donor_tail, donor_head
        network = network.tail_transfer(local, (network.root, top))
        walk.append(network)
    return walk


def parallel_score(edges):
    counts = Counter(edges)
    repeated = sum(copies - 1 for (a, b, _), copies in counts.items() if a != b)
    loops = sum(copies for (a, b, _), copies in counts.items() if a == b)
    return repeated + loops


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    args = parser.parse_args()
    initial = Network.load(json.loads(args.example.read_text()))
    path = repair(initial)
    report = {"rooted_steps": len(path) - 1, "reticulations": initial.validate(),
              "parallel_pairs": [len(step.parallel()) for step in path],
              "projected_defects": [parallel_score(step.project()) for step in path],
              "simple_rooted_partner": path[-1].dump()}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
