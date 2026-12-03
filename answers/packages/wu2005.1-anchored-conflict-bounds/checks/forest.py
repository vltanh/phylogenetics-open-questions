"""Five-taxon compatibility panels and exact min-sum bounds on a panel forest."""

from itertools import combinations
from math import inf


def quartet_slots(taxa):
    return tuple(combinations(taxa, 4))


def pairing_state(taxa, first_side):
    """State is the partner of the least label, in order among the other three."""
    left = set(first_side)
    right = set(taxa) - left
    side = left if taxa[0] in left else right
    partner = next(iter(side - {taxa[0]}))
    return taxa.index(partner) - 1


def compatible_five():
    """Each five-leaf binary tree has two cherries and a middle singleton."""
    taxa = tuple(range(5))
    rows = set()
    for first in combinations(taxa, 2):
        remainder = tuple(sorted(set(taxa) - set(first)))
        for second in combinations(remainder, 2):
            states = []
            for quartet in quartet_slots(taxa):
                cherry = first if set(first) <= set(quartet) else second
                states.append(pairing_state(quartet, cherry))
            rows.add(tuple(states))
    assert len(rows) == 15
    return tuple(sorted(rows))


PANEL_ROWS = compatible_five()
PANEL_SET = frozenset(PANEL_ROWS)


def anchored_panels(n, anchor, slots):
    for others in combinations((x for x in range(n) if x != anchor), 4):
        five = tuple(sorted((*others, anchor)))
        yield tuple(slots[q] for q in quartet_slots(five))


class DisjointSets:
    def __init__(self, n):
        self.parent = list(range(n))
        self.size = [1] * n

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, roots):
        root = max(roots, key=self.size.__getitem__)
        for u in roots:
            if u != root:
                self.parent[u] = root
                self.size[root] += self.size[u]


def select_forest(n, anchor, observations):
    """Take incompatible input panels first, then fill with any acyclic additions."""
    keys = quartet_slots(range(n))
    slots = {key: i for i, key in enumerate(keys)}
    ds = DisjointSets(len(keys))
    selected = []
    for incompatible in True, False:
        for panel in anchored_panels(n, anchor, slots):
            pattern = tuple(observations[j] for j in panel)
            if (pattern not in PANEL_SET) != incompatible:
                continue
            roots = {ds.find(j) for j in panel}
            if len(roots) == len(panel):
                ds.join(roots)
                selected.append(panel)
    return selected


def add_scores(left, right):
    return tuple(a + b for a, b in zip(left, right))


def panel_messages(incoming, outgoing):
    """Min panel cost for each color at the outgoing slot.

    The caller omits the outgoing unary cost, while scores for the other
    four branches include their complete subtrees.
    """
    result = [inf] * 3
    for states in PANEL_ROWS:
        value = sum(incoming[j][states[j]] for j in range(5) if j != outgoing)
        t = states[outgoing]
        result[t] = min(result[t], value)
    return tuple(result)


class PanelForest:
    """An acyclic bipartite graph of quartet variables and five-taxon factors."""

    def __init__(self, nslots, panels):
        self.nslots = nslots
        self.panels = tuple(tuple(p) for p in panels)
        self.adj = [[] for _ in range(nslots + len(self.panels))]
        for p, panel in enumerate(self.panels, nslots):
            if len(panel) != 5 or len(set(panel)) != 5:
                raise ValueError("a panel must have five distinct quartet slots")
            for place, j in enumerate(panel):
                if not 0 <= j < nslots:
                    raise ValueError("panel uses an unknown quartet")
                self.adj[p].append((j, place))
                self.adj[j].append((p, place))

        self.parent = [-1] * len(self.adj)
        self.components = []
        for root in range(nslots):
            if self.parent[root] >= 0:
                continue
            self.parent[root] = root
            queue = [root]
            for u in queue:
                for v, _ in self.adj[u]:
                    if v == self.parent[u]:
                        continue
                    if self.parent[v] >= 0:
                        raise ValueError("panel incidence graph has a cycle")
                    self.parent[v] = u
                    queue.append(v)
            self.components.append(queue)

    def _outgoing(self, unary, incoming, parent, outgoing):
        if outgoing < self.nslots:
            total = unary[outgoing]
            for v, _ in self.adj[outgoing]:
                if v != parent:
                    total = add_scores(total, incoming[v, outgoing])
            return total
        destination = next(place for v, place in self.adj[outgoing] if v == parent)
        slots = tuple(incoming.get((v, outgoing)) for v, _ in self.adj[outgoing])
        return panel_messages(slots, destination)

    def bounds(self, unary):
        """Return the exact forest optimum and every globally pinned forest cost."""
        if len(unary) != self.nslots or any(len(row) != 3 for row in unary):
            raise ValueError("one length-three cost row per quartet is required")
        incoming = {}
        optima = []
        for queue in self.components:
            for u in reversed(queue[1:]):
                parent = self.parent[u]
                incoming[u, parent] = self._outgoing(unary, incoming, parent, u)
            root = queue[0]
            optima.append(min(self._outgoing(unary, incoming, -1, root)))

        optimum = sum(optima)
        if optimum == inf:
            return inf, [(inf, inf, inf)] * self.nslots

        pinned = [None] * self.nslots
        for queue, local in zip(self.components, optima):
            outside = optimum - local
            for u in queue:
                if u < self.nslots:
                    # Prefix and suffix aggregates keep this pass linear at high degree.
                    neighbors = self.adj[u]
                    prefix = [unary[u]]
                    for v, _ in neighbors:
                        prefix.append(add_scores(prefix[-1], incoming[v, u]))
                    pinned[u] = tuple(outside + s for s in prefix[-1])
                    suffix = (0, 0, 0)
                    for i in range(len(neighbors) - 1, -1, -1):
                        v, _ = neighbors[i]
                        if v != self.parent[u]:
                            incoming[u, v] = add_scores(prefix[i], suffix)
                        suffix = add_scores(suffix, incoming[v, u])
                else:
                    for v, _ in self.adj[u]:
                        if v != self.parent[u]:
                            incoming[u, v] = self._outgoing(unary, incoming, v, u)
        return optimum, pinned


def unit_costs(observed, allowed=None):
    if allowed is None:
        allowed = [(0, 1, 2)] * len(observed)
    return [tuple((t != q) if t in domain else inf for t in range(3))
            for q, domain in zip(observed, allowed)]


def restrict_anchor(n, anchor, costs):
    """Exact one-panel reduction once every anchor-containing quartet is fixed."""
    keys = quartet_slots(range(n))
    index = {q: j for j, q in enumerate(keys)}
    chosen = {}
    for q, row in zip(keys, costs):
        if anchor in q:
            live = [t for t, value in enumerate(row) if value < inf]
            if len(live) != 1:
                raise ValueError("each anchor quartet must have one allowed topology")
            chosen[index[q]] = live[0]
    for panel in anchored_panels(n, anchor, index):
        matches = [r for r in PANEL_ROWS if all(r[j] == chosen[k]
                   for j, k in enumerate(panel) if anchor in keys[k])]
        if len(matches) != 1:
            return inf, None
        for j, k in enumerate(panel):
            if anchor not in keys[k]:
                chosen[k] = matches[0][j]
    profile = tuple(chosen[j] for j in range(len(keys)))
    return sum(row[t] for row, t in zip(costs, profile)), profile


def exact_budgeted(n, anchor, costs, budget, selected_forest):
    """Reference branch and bound over anchor-containing quartet variables."""
    anchored = tuple(j for j, q in enumerate(quartet_slots(range(n))) if anchor in q)
    best = inf
    witness = None

    def visit(rows):
        nonlocal best, witness
        value, pinned = selected_forest.bounds(rows)
        if value > budget or value >= best:
            return
        # Remove states above the current strict incumbent bound simultaneously.
        reduced = [tuple(x if lower <= budget and lower < best else inf for x, lower in zip(row, need))
                   for row, need in zip(rows, pinned)]
        if any(min(row) == inf for row in reduced):
            return
        selectable = sorted((sum(t < inf for t in reduced[j]), j) for j in anchored)
        choice = next((j for count, j in selectable if count > 1), None)
        if choice is None:
            value, profile = restrict_anchor(n, anchor, reduced)
            if value <= budget and value < best:
                best, witness = value, profile
            return
        for t in sorted(range(3), key=lambda t: pinned[choice][t]):
            if reduced[choice][t] < inf and pinned[choice][t] < best:
                branch = reduced.copy()
                branch[choice] = tuple(v if i == t else inf for i, v in enumerate(branch[choice]))
                visit(branch)

    visit(costs)
    return (best, witness) if witness is not None else (inf, None)


def main():
    import argparse
    import json
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact", action="store_true", help="also search for the exact optimum")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    n = data["taxa"]
    reference = data["reference"]
    observed = data["observed"]
    budget = data["budget"]
    if not isinstance(n, int) or n < 4 or not isinstance(reference, int) or not 0 <= reference < n:
        parser.error("require at least four taxa and a valid zero-based reference label")
    if not isinstance(budget, int) or budget < 0:
        parser.error("budget must be a nonnegative integer")
    if len(observed) != len(quartet_slots(range(n))) or any(q not in (0, 1, 2) for q in observed):
        parser.error("require one topology in {0,1,2} per quartet in lexicographic order")
    forest = PanelForest(len(observed), select_forest(n, reference, observed))
    costs = unit_costs(observed)
    lower, pinned = forest.bounds(costs)
    output = {"lower": lower, "panels": len(forest.panels),
              "budget_domains": [[t for t in range(3) if row[t] <= budget] for row in pinned]}
    if args.exact:
        value, witness = exact_budgeted(n, reference, costs, budget, forest)
        output["optimum_within_budget"] = None if value == inf else value
        output["quartet_profile"] = witness
    print(json.dumps(output, allow_nan=False))


if __name__ == "__main__":
    main()
