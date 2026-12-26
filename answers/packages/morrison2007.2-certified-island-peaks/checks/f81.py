"""Exact rational F81 profiles and unrooted SPR neighborhoods."""
from dataclasses import dataclass, field
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import count
from math import prod


def edge(a, b):
    return (a, b) if a < b else (b, a)


def adjacency(edges):
    graph = {}
    for a, b in edges:
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)
    return graph


@dataclass(frozen=True)
class Tree:
    """Binary tree with tip labels 0 to n-1 and negative internal node IDs."""
    edges: tuple = field(compare=False)
    n: int
    splits: frozenset = field(init=False)

    def __post_init__(self):
        graph = adjacency(self.edges)
        leaves = {node for node in graph if node >= 0}
        if self.n < 3 or leaves != set(range(self.n)):
            raise ValueError("expected at least three consecutively labelled leaves")
        if any(len(branch) != 2 or branch[0] >= branch[1] for branch in self.edges):
            raise ValueError("each edge must be an ordered pair of distinct endpoints")
        if any(len(graph[node]) != (1 if node >= 0 else 3) for node in graph):
            raise ValueError("expected an unrooted binary tree")
        full = (1 << self.n) - 1
        splits = set()
        seen = set()

        def show_splits(node, parent):
            if node in seen:
                raise ValueError("tree contains a cycle")
            seen.add(node)
            mask = 1 << node if node >= 0 else 0
            for child in graph[node]:
                if child == parent:
                    continue
                subset = show_splits(child, node)
                if 1 < subset.bit_count() < self.n - 1:
                    splits.add(subset if not subset & 1 else full ^ subset)
                mask |= subset
            return mask

        show_splits(0, None)
        if len(seen) != len(graph):
            raise ValueError("tree is disconnected")
        object.__setattr__(self, "splits", frozenset(splits))


def spr_neighbors(tree):
    graph = adjacency(tree.edges)
    branches = set(tree.edges)
    found = {tree}
    for a, b in tree.edges:
        for pruned, joint in ((a, b), (b, a)):
            if joint >= 0:
                continue
            c, d = (v for v in graph[joint] if v != pruned)
            base = {branch for branch in branches if joint not in branch}
            base.add(edge(c, d))
            retained_graph = adjacency(base)
            reachable, todo = {c}, [c]
            while todo:
                for node in retained_graph[todo.pop()]:
                    if node not in reachable:
                        reachable.add(node)
                        todo.append(node)
            for target in base:
                if not set(target) <= reachable:
                    continue
                edges = base - {target}
                edges.update(edge(joint, node) for node in (*target, pruned))
                candidate = Tree(tuple(sorted(edges)), tree.n)
                if candidate not in found:
                    found.add(candidate)
                    yield candidate


class Model:
    """Fixed stationary frequencies and nonnegative integer site weights."""
    def __init__(self, tree, frequencies, patterns):
        self.tree = tree
        self.pi = tuple(map(F, frequencies))
        if len(self.pi) < 2 or min(self.pi) <= 0 or sum(self.pi) != 1:
            raise ValueError("expected positive stationary probabilities summing to one")
        self.states = range(len(self.pi))
        validated = []
        for pattern, weight in patterns:
            pattern = tuple(pattern)
            if len(pattern) != tree.n or any(s is not None and s not in self.states for s in pattern):
                raise ValueError("each site needs one observed or missing state per leaf")
            if not isinstance(weight, int) or weight < 0:
                raise ValueError("expected a nonnegative integral site weight")
            if weight:
                validated.append((pattern, weight))
        self.patterns = tuple(validated)
        graph = adjacency(tree.edges)
        self.root = min(graph)
        self.children = {}
        self.after_children = []
        edge_index = {branch: i for i, branch in enumerate(tree.edges)}

        def postorder(node, parent):
            self.children[node] = [(child, edge_index[edge(node, child)])
                                   for child in graph[node] if child != parent]
            for child, _ in self.children[node]:
                postorder(child, node)
            self.after_children.append(node)

        postorder(self.root, None)

    def transition(self, x):
        return tuple(tuple(x * (i == j) + (1 - x) * self.pi[j] for j in self.states)
                     for i in self.states)

    def envelope(self, a, b):
        return tuple(tuple(b + (1 - b) * self.pi[j] if i == j else (1 - a) * self.pi[j]
                           for j in self.states) for i in self.states)

    def pilot(self, a, b):
        increase = (1 - min(self.pi)) * (b - a)
        return (a + increase) / (1 + increase), 1 + increase

    def likelihood(self, matrices):
        result = F(1)
        for pattern, weight in self.patterns:
            messages = {}
            for node in self.after_children:
                obs = pattern[node] if node >= 0 else None
                factors = []
                for child, branch in self.children[node]:
                    transition = matrices[branch]
                    factors.append([
                        sum(transition[i][j] * messages[child][j] for j in self.states)
                        for i in self.states
                    ])
                messages[node] = tuple(prod(f[i] for f in factors) if obs in (None, i) else 0
                                       for i in self.states)
            result *= sum(self.pi[i] * messages[self.root][i] for i in self.states) ** weight
        return result

    def one_pattern_cap(self, pattern):
        """Maximize over deterministic cuts, keeping the root component open."""
        open_weights = {}

        def closed(status):
            return F(1) if status is None else self.pi[status]

        def save(table, status, value):
            table[status] = max(table.get(status, F(0)), value)

        for node in self.after_children:
            obs = pattern[node] if node >= 0 else None
            current = {obs: F(1)}
            for child, _ in self.children[node]:
                new = {}
                for parent_state, value in current.items():
                    for child_state, child_value in open_weights[child].items():
                        weight = value * child_value
                        save(new, parent_state, weight * closed(child_state))
                        if parent_state is None or child_state is None or parent_state == child_state:
                            joined = child_state if parent_state is None else parent_state
                            save(new, joined, weight)
                current = new
            open_weights[node] = current
        return max(value * closed(status) for status, value in open_weights[self.root].items())

    def profile_cap(self):
        return prod(self.one_pattern_cap(pattern) ** weight for pattern, weight in self.patterns)

    def box_bounds(self, box):
        pilot = [self.pilot(a, b)[0] for a, b in box]
        lower = self.likelihood([self.transition(x) for x in pilot])
        upper = self.likelihood([self.envelope(a, b) for a, b in box])
        return lower, upper


def profile_interval(model, relative_error, max_splits, witnesses=()):
    """Profile all branch lengths, returning valid bounds even at the work cap."""
    if relative_error < 0 or max_splits < 0:
        raise ValueError("precision and work cap must be nonnegative")
    root = ((F(0), F(1)),) * len(model.tree.edges)
    cap = model.profile_cap()
    if len(model.patterns) <= 1:
        return cap, cap, 0
    lower, upper = model.box_bounds(root)
    for assignment in witnesses:
        assignment = tuple(map(F, assignment))
        if len(assignment) != len(root) or any(not 0 <= x <= 1 for x in assignment):
            raise ValueError("witnesses must be in the branch-retention cube")
        value = model.likelihood([model.transition(x) for x in assignment])
        lower = max(lower, value)
    sequence = count()
    queue = [(-min(cap, upper), next(sequence), root)]
    split = 0
    while queue and -queue[0][0] > (1 + relative_error) * lower and split < max_splits:
        _, _, box = heappop(queue)
        dim = max(range(len(box)), key=lambda i: box[i][1] - box[i][0])
        a, b = box[dim]
        mid = (a + b) / 2
        split += 1
        for window in ((a, mid), (mid, b)):
            child = box[:dim] + (window,) + box[dim + 1:]
            lo, hi = model.box_bounds(child)
            lower = max(lower, lo)
            if min(hi, cap) > lower:
                heappush(queue, (-min(hi, cap), next(sequence), child))
    return lower, max(lower, -queue[0][0] if queue else lower), split
