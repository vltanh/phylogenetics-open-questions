"""Choose orienting leaves on a weighted rooted backbone with bounded LCA error."""

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
import json


class Backbone:
    """Rooted weighted tree with ancestor jumps and subtree intervals."""

    def __init__(self, root, edges):
        self.root = root
        self.parent = {root: root}
        self.children = defaultdict(list)
        lengths = {}
        for parent, child, length in edges:
            length = Fraction(length)
            if child in self.parent or length <= 0:
                raise ValueError("Expected a rooted tree with positive edge lengths")
            self.parent[child] = parent
            self.children[parent].append(child)
            lengths[child] = length
        self.depth, self.start, self.end = {root: Fraction(0)}, {}, {}
        order = []
        stack = [(root, False)]
        while stack:
            u, leaving = stack.pop()
            if leaving:
                self.end[u] = len(order)
                continue
            self.start[u] = len(order)
            order.append(u)
            stack.append((u, True))
            for v in reversed(self.children[u]):
                self.depth[v] = self.depth[u] + lengths[v]
                stack.append((v, False))
        if len(order) != len(self.parent):
            raise ValueError("Expected all edges to be reachable from the root")
        self.leaves = {u for u in order if not self.children[u]}
        self.jumps = [self.parent]
        for _ in range(len(order).bit_length() - 1):
            previous = self.jumps[-1]
            self.jumps.append({u: previous[previous[u]] for u in order})

    def descendant(self, vertex, ancestor):
        return self.start[ancestor] <= self.start[vertex] < self.end[ancestor]

    def first_beyond(self, leaf, depth):
        """Find the child endpoint of the edge cut at the given depth."""
        if self.depth[leaf] <= depth:
            return None
        node = leaf
        for jump in reversed(self.jumps):
            ancestor = jump[node]
            if self.depth[ancestor] > depth:
                node = ancestor
        return node

    def lca(self, a, b):
        if self.descendant(b, a):
            return a
        for jump in reversed(self.jumps):
            if not self.descendant(b, jump[a]):
                a = jump[a]
        return self.parent[a]

    def score(self, point, leaf):
        """Exact LCA depth for the attachment point (edge child, absolute depth)."""
        child, depth = point
        if self.descendant(leaf, child):
            return depth
        return self.depth[self.lca(child, leaf)]


@dataclass(frozen=True)
class Guard:
    leaf: int
    direction: int
    edge_child: int
    threshold: Fraction
    error: Fraction
    cost: Fraction


def maximal_guards(tree, centroid, errors, costs=None):
    """Return one least-cost leaf for each maximal open region."""
    if len(tree.children[centroid]) != 2:
        raise ValueError("Expected two children below the centroid")
    costs = costs or {}
    h = tree.depth[centroid]
    cuts = {}
    for leaf, error in errors.items():
        if leaf not in tree.leaves or not tree.descendant(leaf, centroid):
            raise ValueError("An orienting leaf must be below the centroid")
        error, cost = Fraction(error), Fraction(costs.get(leaf, 1))
        if error <= 0 or cost <= 0:
            raise ValueError("Provide positive radii and probe costs")
        threshold = h + 2 * error
        child = tree.first_beyond(leaf, threshold)
        if child is None:
            continue
        direction = tree.first_beyond(leaf, h)
        candidate = Guard(leaf, direction, child, threshold, error, cost)
        current = cuts.get(child)
        if current is None or (threshold, cost, leaf) < (current.threshold, current.cost, current.leaf):
            cuts[child] = candidate
    result = []
    pending = list(reversed(tree.children[centroid]))
    while pending:
        node = pending.pop()
        if node in cuts:
            result.append(cuts[node])
        else:
            pending.extend(reversed(tree.children[node]))
    return result


def region_masses(tree, guards, targets):
    """Sum an arbitrary discrete attachment measure over the disjoint regions."""
    owners = {}
    masses = {guard: Fraction(0) for guard in guards}
    for guard in guards:
        queue = [guard.edge_child]
        for u in queue:
            owners[u] = guard
            queue.extend(tree.children[u])
    for child, depth, mass in targets:
        depth, mass = Fraction(depth), Fraction(mass)
        if child == tree.root or not tree.depth[tree.parent[child]] < depth < tree.depth[child]:
            raise ValueError("An attachment must be inside its designated edge")
        if mass < 0:
            raise ValueError("Attachment masses must be nonnegative")
        guard = owners.get(child)
        if guard is not None and depth > guard.threshold:
            masses[guard] += mass
    return masses


def choose_guards(tree, centroid, errors, *, costs=None, budget=None, targets=()):
    guards = maximal_guards(tree, centroid, errors, costs)
    if budget is None:
        return guards
    if budget < 0:
        raise ValueError("The probe budget must be nonnegative")
    masses = region_masses(tree, guards, targets)
    return sorted(guards, key=lambda guard: (-masses[guard], guard.cost, guard.leaf))[:budget]


def certify(tree, centroid, guards, observe, *, centroid_interval=None):
    """Return (direction, witness leaf, number of probes), or abstain.

    A child vertex identifies a downward direction. The string 'up' identifies
    the parent direction. An external centroid interval can make the numerical
    check more conservative than the planning depth.
    """
    h = tree.depth[centroid]
    lower, upper = centroid_interval or (h, h)
    if not lower <= h <= upper:
        raise ValueError("The interval must contain the planning depth")
    count = 0
    for guard in guards:
        count += 1
        estimate = Fraction(observe(guard.leaf))
        if estimate - guard.error > upper:
            return guard.direction, guard.leaf, count
        if estimate + guard.error < lower:
            return "up", guard.leaf, count
    return None, None, count


def certify_provider(tree, centroid, guards, provider, taxon, *, centroid_interval=None):
    """Use the pinned SRNJ DistanceProvider.dist interface one leaf at a time."""
    return certify(tree, centroid, guards, lambda leaf: provider.dist(taxon, leaf)[0],
                   centroid_interval=centroid_interval)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON backbone, radii, target masses and probe observations")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        data = json.load(stream)
    tree = Backbone(data["root"], data["edges"])
    centroid = data["centroid"]
    errors = {int(leaf): value for leaf, value in data["errors"].items()}
    costs = {int(leaf): value for leaf, value in data.get("costs", {}).items()}
    guards = choose_guards(tree, centroid, errors, costs=costs, budget=data.get("budget"),
                           targets=data.get("targets", []))
    result = {"selected_leaves": [guard.leaf for guard in guards]}
    if "observations" in data:
        direction, leaf, count = certify(tree, centroid, guards,
                                         lambda chosen: data["observations"][str(chosen)])
        result.update(direction=direction, witness_leaf=leaf, probes=count)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
