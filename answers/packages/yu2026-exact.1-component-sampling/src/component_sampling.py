"""Exact uniform sampling from fixed leaf and reticulation tiers."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import permutations, product
from math import comb
import random


def slot(target, side):
    """Use negative labels for port leaves and positive labels for sampled taxa."""
    return -(2 * (target - 1) + side + 1)


def decode_slot(label):
    index, side = divmod(-label - 1, 2)
    return index + 1, side


@dataclass(frozen=True)
class Template:
    ports: tuple[tuple[int, ...], ...]
    forbidden: tuple[tuple[tuple[int, int], ...], ...]


def templates(r):
    """List component multigraphs with labelled reticulations and parent slots."""
    parent_lists = [tuple(j for j in range(r + 1) if j != vertex)
                    for vertex in range(1, r + 1)]
    for parents in product(*(tuple(product(choices, repeat=2)) for choices in parent_lists)):
        reached = {0}
        while True:
            added = {v for v, ps in enumerate(parents, 1) if v not in reached and set(ps) <= reached}
            if not added:
                break
            reached.update(added)
        if len(reached) != r + 1:
            continue
        ports = [[] for _ in range(r + 1)]
        forbidden = [[] for _ in range(r + 1)]
        for vertex, (first, second) in enumerate(parents, 1):
            a, b = slot(vertex, 0), slot(vertex, 1)
            ports[first].append(a)
            ports[second].append(b)
            if first == second:
                forbidden[first].append((a, b))
        yield Template(tuple(map(tuple, ports)), tuple(map(tuple, forbidden)))


@cache
def allowed_series(ports, forbidden):
    """Coefficients of the one-component EGF as a Laurent polynomial in u."""
    if ports == 0:
        return {0: 1, 1: -1}
    result = {}
    for removed in range(forbidden + 1):
        derivative = ports - removed
        coefficient = 1
        for odd in range(1, 2 * derivative - 2, 2):
            coefficient *= odd
        result[1 - 2 * derivative] = (-1) ** removed * comb(forbidden, removed) * coefficient
    return result


def times(first, second):
    result = defaultdict(int)
    for power_a, a in first.items():
        for power_b, b in second.items():
            result[power_a + power_b] += a * b
    return {power: coefficient for power, coefficient in result.items() if coefficient}


def suffix_series(template):
    suffixes = [{0: 1}]
    for ports, forbidden in reversed(tuple(zip(template.ports, template.forbidden))):
        suffixes.append(times(allowed_series(len(ports), len(forbidden)), suffixes[-1]))
    return suffixes[::-1]


def power_values(power, n):
    """Values of k! [z^k] (1 - 2z)^(power/2) for every k <= n."""
    values = [1]
    for k in range(n):
        values.append(values[-1] * (2 * k - power))
    return values


@dataclass
class ComponentTree:
    arcs: list[tuple[int, int]]
    leaves: dict[int, int]


def uniform_tree(labels, rng):
    """Insert each new label on a uniform edge, counting the stem edge."""
    root_arc = (0, 1)
    tree = ComponentTree([root_arc], {1: labels[0]})
    for index, label in enumerate(labels[1:], start=1):
        i = rng.randrange(len(tree.arcs))
        parent, child = tree.arcs[i]
        branch = 2 * index
        leaf = branch + 1
        tree.arcs[i] = (parent, branch)
        tree.arcs.extend(((branch, child), (branch, leaf)))
        tree.leaves[leaf] = label
    return tree


def allowed_tree(labels, forbidden, rng):
    while True:
        tree = uniform_tree(labels, rng)
        parents = {tree.leaves[b]: a for a, b in tree.arcs if b in tree.leaves}
        if all(parents[a] != parents[b] for a, b in forbidden):
            return tree


def component_signature(tree, intern, relabel):
    """Equivalence of rooted unordered trees with distinct fixed leaf tokens."""
    children = defaultdict(list)
    for parent, child in tree.arcs:
        children[parent].append(child)
    order = [0]
    for node in order:
        order.extend(children[node])
    signatures = {}
    for node in reversed(order):
        if node in tree.leaves:
            key = ("tip", relabel(tree.leaves[node]))
        else:
            key = ("node", *sorted(signatures[child] for child in children[node]))
        signatures[node] = intern.setdefault(key, len(intern))
    return signatures[0]


def group_elements(r):
    for rest in permutations(range(1, r + 1)):
        for flips in product((0, 1), repeat=r):
            yield (0, *rest), flips


def rename_port(label, permutation, flips):
    target, side = decode_slot(label)
    return slot(permutation[target], side ^ flips[target - 1])


def template_stabilizer(template):
    by_parent = tuple(map(set, template.ports))
    return tuple(
        (permutation, flips)
        for permutation, flips in group_elements(len(by_parent) - 1)
        if all(
            {rename_port(label, permutation, flips) for label in port_set}
            == by_parent[permutation[parent]]
            for parent, port_set in enumerate(by_parent)
        )
    )


def stabilizer_size(components, members=None):
    """Count the relabellings that preserve a decorated tuple of component trees."""
    r = len(components) - 1
    intern = {}
    original = tuple(component_signature(tree, intern, lambda label: label) for tree in components)
    if members is None:
        members = group_elements(r)
    count = 0
    for permutation, flips in members:
        def relabel(label):
            return label if label > 0 else rename_port(label, permutation, flips)

        # Each comparison uses the same identifiers as the original but need
        # not keep any transient signature after this group element.
        comparison = intern.copy()
        if all(original[permutation[i]] == component_signature(tree, comparison, relabel)
               for i, tree in enumerate(components)):
            count += 1
    return count


@dataclass(frozen=True)
class Network:
    """Vertex numbering is arbitrary; only taxon labels are retained."""
    root: int
    arcs: tuple[tuple[int, int], ...]
    taxa: tuple[tuple[int, int], ...]


def assemble(components):
    seen = {}
    taxa = []
    for component, tree in enumerate(components):
        for node in range(2 * len(tree.leaves)):
            if tree.leaves.get(node, 1) > 0:
                vertex = len(seen)
                seen[component, node] = vertex
                if node in tree.leaves:
                    taxa.append((vertex, tree.leaves[node]))
    arcs = []
    for component, tree in enumerate(components):
        for a, b in tree.arcs:
            label = tree.leaves.get(b, 1)
            dest = (component, b) if label > 0 else (decode_slot(label)[0], 0)
            arcs.append((seen[component, a], seen[dest]))
    return Network(seen[0, 0], tuple(arcs), tuple(taxa))


class ComponentSampler:
    """Precompute exact integer weights for a nonempty (n, r) tier."""

    def __init__(self, n, r):
        if n < 1 or r < 0:
            raise ValueError("require at least one taxon and a nonnegative reticulation count")
        self.n = n
        self.r = r
        self.power_table = {exponent: power_values(exponent, n)
                            for exponent in range(-4 * r, r + 2)}
        self.options = []
        self.weights = []
        for template in templates(r):
            count = self.coefficient(suffix_series(template)[0], n)
            if count:
                self.options.append(template)
                self.weights.append(count)
        self.total = sum(self.weights)
        if not self.total:
            raise ValueError("the chosen tier is empty")

        # Full network automorphisms are a 2-subgroup of the template stabilizer.
        self.template_groups = [template_stabilizer(template) for template in self.options]
        self.caps = [len(group) & -len(group) for group in self.template_groups]
        self.corrected_weights = [weight * cap for weight, cap in zip(self.weights, self.caps)]

    def coefficient(self, series, n):
        return sum(coefficient * self.power_table[exponent][n]
                   for exponent, coefficient in series.items())

    def marked_draw(self, rng):
        return self.draw_decoration(choose_weighted(self.weights, rng), rng)

    def draw_decoration(self, index, rng):
        template = self.options[index]
        suffixes = suffix_series(template)
        remaining = list(range(1, self.n + 1))
        components = []
        for i, (ports, forbidden) in enumerate(zip(template.ports, template.forbidden)):
            local = allowed_series(len(ports), len(forbidden))
            remaining_count = len(remaining)
            weights = [
                binomial * self.coefficient(local, s)
                * self.coefficient(suffixes[i + 1], remaining_count - s)
                for s, binomial in enumerate(binomial_row(remaining_count))
            ]
            size = choose_weighted(weights, rng)
            leaves = rng.sample(remaining, size)
            assigned = set(leaves)
            remaining = [label for label in remaining if label not in assigned]
            components.append(allowed_tree(leaves + list(ports), forbidden, rng))
        return tuple(components)

    def draw(self, rng=None):
        """Return one network, uniform up to taxon-preserving isomorphism."""
        if rng is None:
            rng = random.Random()
        while True:
            index = choose_weighted(self.corrected_weights, rng)
            components = self.draw_decoration(index, rng)
            multiplicity = stabilizer_size(components, self.template_groups[index])
            if rng.randrange(self.caps[index]) < multiplicity:
                return assemble(components)


def binomial_row(n):
    value = 1
    yield value
    for k in range(n):
        value = value * (n - k) // (k + 1)
        yield value


def choose_weighted(weights, rng):
    target = rng.randrange(sum(weights))
    for i, weight in enumerate(weights):
        if target < weight:
            return i
        target -= weight
    raise RuntimeError("positive total weight did not select a category")
