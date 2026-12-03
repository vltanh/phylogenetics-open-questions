"""Exact mass propagation for panels of unrooted binary trees."""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import factorial, lcm


@dataclass
class Tree:
    edges: dict[int, set[int]]
    leaves: dict[int, int]  # Current leaf vertex -> bit mask of original labels.

    def cherries(self):
        for vertex, neighbors in self.edges.items():
            if vertex in self.leaves:
                continue
            pair = sorted(self.leaves[u] for u in neighbors if u in self.leaves)
            if len(pair) == 2:
                yield tuple(pair), vertex

    def contract(self, center, pair):
        deleted = [v for v in self.edges[center] if self.leaves.get(v) in pair]
        assert len(deleted) == 2
        removed = set(deleted)
        edges = {v: adj - removed for v, adj in self.edges.items() if v not in removed}
        leaves = {v: mask for v, mask in self.leaves.items() if v not in removed}
        leaves[center] = pair[0] | pair[1]
        return Tree(edges, leaves)


def history_counts(tree):
    """Return total histories and all first-cherry counts in linear arithmetic."""
    if len(tree.leaves) == 3:
        return 1, {}
    internal = {v: [u for u in adj if u not in tree.leaves]
                for v, adj in tree.edges.items() if v not in tree.leaves}
    count = len(internal)
    root = next(iter(internal))
    order = [root]
    parent = {root: None}
    for node in order:
        for neighbor in internal[node]:
            if neighbor != parent[node]:
                parent[neighbor] = node
                order.append(neighbor)
    subtree = {v: 1 for v in order}
    product = 1
    for node in reversed(order[1:]):
        subtree[parent[node]] += subtree[node]
        product *= subtree[node]

    center = {root: factorial(count - 1) // product}
    side = {}
    for node in order[1:]:
        up = parent[node]
        side[node, up] = subtree[node]
        side[up, node] = count - subtree[node]
        center[node], remainder = divmod(center[up] * side[node, up], side[up, node])
        assert remainder == 0

    messages = {}

    def message(start, node):
        value = Fraction(center[node])
        for neighbor in internal[node]:
            if neighbor != start:
                size = side[node, neighbor]
                value += Fraction(size, size - 1) * messages[node, neighbor]
        return value

    for node in reversed(order[1:]):
        messages[parent[node], node] = message(parent[node], node)
    for node in order[1:]:
        messages[node, parent[node]] = message(node, parent[node])

    first = {}
    for pair, vertex in tree.cherries():
        continuations = messages[vertex, internal[vertex][0]] / (count - 1)
        assert continuations.denominator == 1
        first[pair] = continuations.numerator
    return sum(center.values()), first


def panel_step(panel):
    """Each entry contains a topology ID, residual tree and fixed mass/history."""
    options = {}
    for taxon_tree, tree, mass in panel:
        _, first = history_counts(tree)
        for pair, vertex in tree.cherries():
            if first[pair] and mass:
                value = Fraction(mass * first[pair])
                options.setdefault(pair, []).append((value, taxon_tree, tree, vertex, mass))
    return options


def draw(weights, rng):
    divisor = lcm(*(w.denominator for w in weights.values()))
    integer = {key: int(divisor * value) for key, value in weights.items()}
    pick = rng.randrange(sum(integer.values()))
    for key, weight in integer.items():
        if pick < weight:
            return key
        pick -= weight
    raise AssertionError("positive integer weights must exhaust the draw")


def sample_panel(trees, weights, rng):
    """Sample a topology ID and a complete history with exact rational masses."""
    if len(trees) != len(weights) or not trees:
        raise ValueError("one weight is needed for each topology")
    if any(weight < 0 for weight in weights) or not any(weights):
        raise ValueError("weights must be nonnegative with a positive sum")
    labels = set(trees[0].leaves.values())
    if len(labels) < 3 or any(set(tree.leaves.values()) != labels for tree in trees):
        raise ValueError("each tree must have the same set of at least three leaves")
    panel = [(i, tree, Fraction(w) / history_counts(tree)[0])
             for i, (tree, w) in enumerate(zip(trees, weights)) if w]
    history = []
    while len(panel[0][1].leaves) > 3:
        options = panel_step(panel)
        pair = draw({pair: sum(x[0] for x in entries)
                     for pair, entries in options.items()}, rng)
        history.append(pair)
        panel = [(i, tree.contract(vertex, pair), mass)
                 for _, i, tree, vertex, mass in options[pair]]
    chosen = draw({i: mass for i, _, mass in panel}, rng)
    return chosen, tuple(history)


def constrained_sampler(root, outgoing, terminal, weights):
    """Build exact weights on a finite ranked DAG, retaining parallel moves.

    outgoing(state) lists immutable (move, child) pairs. terminal(state) is
    a hashable label for a terminal state and None for a nonterminal state.
    Returns the callable selecting a move and a diagnostic of reachable labels.
    """
    @cache
    def counts(state):
        label = terminal(state)
        if label is not None:
            return {label: 1}
        totals = {}
        for _, child in outgoing(state):
            for key, value in counts(child).items():
                totals[key] = totals.get(key, 0) + value
        return totals

    root_counts = counts(root)
    if any(weight < 0 for weight in weights.values()):
        raise ValueError("negative topology weight")
    unreachable = {label for label, weight in weights.items()
                   if weight and label not in root_counts}
    rate = {label: Fraction(weight, root_counts[label])
            for label, weight in weights.items() if weight and label in root_counts}
    if not rate:
        raise ValueError("all positive-weight outcomes are unreachable")

    def mass(state):
        return sum(rate.get(label, 0) * value for label, value in counts(state).items())

    def choices(state):
        return [(move, child, mass(child) / mass(state))
                for move, child in outgoing(state) if mass(child)]

    return choices, unreachable


@dataclass(frozen=True)
class DistanceState:
    """Exact mutual-minimum model, with no Clearcut additivity pass."""
    tips: tuple[int, ...]
    rows: tuple[tuple[Fraction, ...], ...]
    splits: frozenset[int]

    @classmethod
    def from_matrix(cls, rows):
        n = len(rows)
        if n < 3 or any(len(row) != n for row in rows):
            raise ValueError("expected a square matrix with at least three leaves")
        if any(rows[i][i] or any(rows[i][j] != rows[j][i] for j in range(i))
               for i in range(n)):
            raise ValueError("expected a symmetric zero-diagonal matrix")
        return cls(tuple(1 << i for i in range(n)),
                   tuple(tuple(Fraction(x) for x in row) for row in rows), frozenset())

    def terminal(self):
        return self.splits if len(self.tips) == 3 else None

    def children(self):
        n = len(self.tips)
        if n == 3:
            return
        row_sum = list(map(sum, self.rows))

        def score(i, j):
            return (n - 2) * self.rows[i][j] - row_sum[i] - row_sum[j]

        minimum = [min(score(i, j) for j in range(n) if i != j) for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if score(i, j) == minimum[i] == minimum[j]:
                    pair = tuple(sorted((self.tips[i], self.tips[j])))
                    merged = pair[0] | pair[1]
                    keep = [k for k in range(n) if k not in (i, j)]
                    reduced = [(self.rows[i][k] + self.rows[j][k] - self.rows[i][j]) / 2
                               for k in keep]
                    new_rows = tuple(tuple(self.rows[k][ell] for ell in keep) + (reduced[r],)
                                     for r, k in enumerate(keep)) + (tuple(reduced) + (Fraction(0),),)
                    split = min(merged, sum(self.tips) ^ merged)
                    tips = tuple(self.tips[k] for k in keep) + (merged,)
                    yield pair, DistanceState(tips, new_rows, self.splits | {split})
