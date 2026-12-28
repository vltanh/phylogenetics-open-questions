"""Exact compatible weights for weighted semi-directed blob-template libraries."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Template:
    ports: dict
    undirected: tuple
    directed: tuple

    def analyze(self):
        """Recover allowable bridge entries and each hybrid's descendant ports.

        Port labels here are scaffold neighbors. Each port's attachment
        vertex is inside the template, while the bridge is added by gluing.
        The rooted binary graph and bridge-free internal shape are hypotheses.
        """
        vertices = set(self.ports.values())
        tree = defaultdict(list)
        incoming = Counter()
        for left, right in self.undirected:
            vertices.update((left, right))
            tree[left].append(right)
            tree[right].append(left)
        for left, right in self.directed:
            vertices.update((left, right))
            incoming[right] += 1
        if any(degree != 2 for degree in incoming.values()):
            raise ValueError("each hybrid must have two incoming arcs")
        visited = set()
        assigned = list(self.directed)
        root_component = None
        for start in vertices:
            if start in visited:
                continue
            component = {start}
            stack = [(start, None)]
            while stack:
                node, parent = stack.pop()
                for nbr in tree[node]:
                    if nbr == parent:
                        continue
                    if nbr in component:
                        raise ValueError("undirected edges must form a forest")
                    component.add(nbr)
                    stack.append((nbr, node))
            visited.update(component)
            entries = component & incoming.keys()
            if len(entries) > 1:
                raise ValueError("an undirected component has two hybrids")
            if not entries:
                if root_component is not None:
                    raise ValueError("multiple root components")
                root_component = component
                continue
            source = next(iter(entries))
            stack = [(source, None)]
            while stack:
                node, parent = stack.pop()
                for nbr in tree[node]:
                    if nbr != parent:
                        assigned.append((node, nbr))
                        stack.append((nbr, node))
        if root_component is None:
            raise ValueError("no root component")
        allowed = frozenset(p for p, attachment in self.ports.items() if attachment in root_component)
        internal = any(tree[node] for node in root_component)
        # One orientation suffices for descendant signatures, even when the
        # chosen orientation of the root component is only an internal device.
        stack = [(next(iter(root_component)), None)]
        while stack:
            node, parent = stack.pop()
            for nbr in tree[node]:
                if nbr != parent:
                    assigned.append((node, nbr))
                    stack.append((nbr, node))
        children = {v: [] for v in vertices}
        degree = dict.fromkeys(vertices, 0)
        for left, right in assigned:
            children[left].append(right)
            degree[right] += 1
        queue = [v for v in vertices if degree[v] == 0]
        for v in queue:
            for u in children[v]:
                degree[u] -= 1
                if degree[u] == 0:
                    queue.append(u)
        if len(queue) != len(vertices):
            raise ValueError("the forced directions induce a cycle")
        if not allowed and not internal:
            raise ValueError("the template has no root placement")
        descendants = defaultdict(set)
        for port, at in self.ports.items():
            descendants[at].add(port)
        for v in reversed(queue):
            for u in children[v]:
                descendants[v].update(descendants[u])
        signatures = Counter(frozenset(descendants[v]) for v in incoming)
        return allowed, internal, signatures


class Arithmetic:
    """Scalar arithmetic tape with division-free reverse derivatives."""

    def __init__(self):
        self.nodes = []
        self.zero = self.leaf(0)
        self.one = self.leaf(1)

    def leaf(self, value):
        ref = len(self.nodes)
        self.nodes.append((value, ()))
        return ref

    def binary(self, op, x, y):
        a, b = self.nodes[x][0], self.nodes[y][0]
        if op == "+":
            value, partial = a + b, (1, 1)
        elif op == "-":
            value, partial = a - b, (1, -1)
        elif op == "*":
            value, partial = a * b, (b, a)
        else:
            raise ValueError(op)
        ref = len(self.nodes)
        self.nodes.append((value, tuple(zip((x, y), partial))))
        return ref

    def total(self, items):
        result = self.zero
        for ref in items:
            result = self.binary("+", result, ref)
        return result

    def derivatives(self, output):
        gradient = [0] * len(self.nodes)
        gradient[output] = 1
        for ref in reversed(range(output + 1)):
            for i, partial in self.nodes[ref][1]:
                gradient[i] += gradient[ref] * partial
        return gradient


def profile_weights(tree, libraries, reference):
    """Return total feasible weight and each template's compatible weight.

    tree maps scaffold vertices to iterable neighbors. Its order is arbitrary.
    libraries[v] lists (accepted_neighbor_set, internal_root, weight) triples.
    Every accepted entry must name a neighbor, and a template must support an
    internal root or at least one of its port edges. The scaffold is a nonempty
    undirected tree. Weights use exact arithmetic, with zero allowed.
    """
    tree = {v: tuple(neighbors) for v, neighbors in tree.items()}
    neighbor_sets = {v: set(neighbors) for v, neighbors in tree.items()}
    if (reference not in tree or
            any(len(neighbors) != len(neighbor_sets[v]) or v in neighbor_sets[v] or
                any(v not in neighbor_sets.get(u, ()) for u in neighbors)
                for v, neighbors in tree.items())):
        raise ValueError("the scaffold must be a nonempty simple undirected tree")
    no_parent = object()
    parent = {reference: no_parent}
    order = [reference]
    for v in order:
        for u in tree[v]:
            if u == parent[v]:
                continue
            if u in parent:
                raise ValueError("the scaffold must be a tree")
            parent[u] = v
            order.append(u)
    if len(order) != len(tree):
        raise ValueError("the scaffold is disconnected")

    arithmetic = Arithmetic()
    variables = {}
    sums = {}
    owners = {}
    for v in tree:
        neighbors = neighbor_sets[v]
        refs = []
        port_weights = {u: [] for u in tree[v]}
        for allowed, internal, weight in libraries[v]:
            if not allowed <= neighbors or (not allowed and not internal) or weight < 0:
                raise ValueError("invalid port mask, root placement or weight")
            ref = arithmetic.leaf(Fraction(weight))
            refs.append(ref)
            for u in allowed:
                port_weights[u].append(ref)
        variables[v] = refs
        for u in tree[v]:
            sums[v, u] = arithmetic.total(port_weights[u])
        total = arithmetic.total(refs)
        owners[v] = (total if v == reference else
                     arithmetic.binary("-", total, sums[v, parent[v]]))

    message = {}
    for v in reversed(order[1:]):
        p = parent[v]
        result = sums[v, p]
        for u in tree[v]:
            if u != p:
                result = arithmetic.binary("*", result, message[u, v])
        message[v, p] = result

    owner_terms = []
    for v in order:
        neighbors = list(tree[v])
        prefix = [arithmetic.one]
        for u in neighbors:
            prefix.append(arithmetic.binary("*", prefix[-1], message[u, v]))
        owner_terms.append(arithmetic.binary("*", owners[v], prefix[-1]))
        suffix = arithmetic.one
        for index in reversed(range(len(neighbors))):
            u = neighbors[index]
            if u != parent[v]:
                result = arithmetic.binary("*", sums[v, u], prefix[index])
                message[v, u] = arithmetic.binary("*", result, suffix)
            suffix = arithmetic.binary("*", suffix, message[u, v])

    partition = arithmetic.total(owner_terms)
    gradient = arithmetic.derivatives(partition)
    counts = {v: tuple(arithmetic.nodes[ref][0] * gradient[ref] for ref in refs)
              for v, refs in variables.items()}
    return arithmetic.nodes[partition][0], counts


def event_weights(template_weights, signatures, event):
    """Weight of a local event predicate on the hybrid signature multiset."""
    return sum(weight for weight, signature in zip(template_weights, signatures, strict=True) if event(signature))
