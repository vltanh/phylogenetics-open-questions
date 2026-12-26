"""Finite checks of the exact offset, routing, and graft product."""
from itertools import combinations, product
import json


class Graph:
    def __init__(self):
        self.children = []
        self.labels = {}
        self.root = None

    def vertex(self, label=None):
        index = len(self.children)
        self.children.append([])
        if label is not None:
            self.labels[index] = label
        return index

    def edge(self, tail, head):
        self.children[tail].append(head)

    def comb(self, attachments):
        root = attachments[-1]
        for side in reversed(attachments[:-1]):
            parent = self.vertex()
            self.edge(parent, side)
            self.edge(parent, root)
            root = parent
        return root

    def parents(self):
        result = [[] for _ in self.children]
        for u, successors in enumerate(self.children):
            for v in successors:
                result[v].append(u)
        return result

    def validate(self):
        parents = self.parents()
        assert self.root is not None and not parents[self.root]
        assert len(set(self.labels.values())) == len(self.labels)
        for v, successors in enumerate(self.children):
            assert len(successors) == len(set(successors)) <= 2
            assert (not successors) == (v in self.labels)
            if v != self.root:
                assert 1 <= len(parents[v]) <= 2
        pending = [len(row) for row in parents]
        order = [self.root]
        for u in order:
            for v in self.children[u]:
                pending[v] -= 1
                if pending[v] == 0:
                    order.append(v)
        assert len(order) == len(self.children)

    def displayed(self, keep, hybrid_choice):
        def visit(v):
            if v in self.labels:
                return ("label", self.labels[v]) if self.labels[v] in keep else None
            children = []
            for w in self.children[v]:
                if hybrid_choice.get(w, v) == v:
                    child = visit(w)
                    if child is not None:
                        children.append(child)
            if len(children) < 2:
                return children[0] if children else None
            return ("pair", *sorted(children, key=repr))

        return visit(self.root)

    def displays(self, keep):
        parents = self.parents()
        hybrids = [i for i, row in enumerate(parents) if len(row) == 2]
        for choices in product(*(parents[i] for i in hybrids)):
            yield self.displayed(keep, dict(zip(hybrids, choices)))


def sublabels(labels):
    for size in range(len(labels) + 1):
        for subset in combinations(sorted(labels), size):
            yield frozenset(subset)


def optimum(left, right, weights=None):
    labels = set(left.labels.values()) & set(right.labels.values())
    if weights is None:
        weights = dict.fromkeys(labels, 1)
    result = 0
    for retained in sublabels(labels):
        score = sum(weights[label] for label in retained)
        if score <= result:
            continue
        left_trees = set(left.displays(retained))
        if any(tree in left_trees for tree in right.displays(retained)):
            result = score
    return result


def pair_family(q, triples):
    pairs = {(i, q + i) for i in range(q)} | {(q + i, i) for i in range(q)}
    for x, _, z in triples:
        pairs.add((x, z))
        pairs.add((q + z, q + x))
    return pairs


def is_matching(triples):
    return all(len(set(coordinate)) == len(triples) for coordinate in zip(*triples))


def reduction(q, triples, compact_guards=False):
    pairs = pair_family(q, triples)
    count = 2 * q
    terminal_size = len(pairs) + len(triples)
    weights = {}

    def cluster(graph, tag, size):
        if compact_guards:
            weights[tag] = size
            return graph.vertex(tag)
        return graph.comb([graph.vertex((tag, i)) for i in range(size)])

    def triple_leaf(graph, triple):
        tag = ("m", triple)
        weights[tag] = 1
        return graph.vertex(tag)

    def pair_leaf(graph, pair):
        tag = ("b", pair)
        weights[tag] = 1
        return graph.vertex(tag)

    left = Graph()
    attachments = [cluster(left, ("a", 0), 6)]
    for x in range(count):
        for pair in sorted(pair for pair in pairs if pair[0] == x):
            group = [triple_leaf(left, e) for e in sorted(triples) if (e[0], e[2]) == pair]
            attachments.append(left.comb(group + [pair_leaf(left, pair)]))
        attachments.append(cluster(left, ("a", x + 1), 6))
    attachments.append(cluster(left, ("d", 0), terminal_size))
    left.root = left.comb(attachments)

    right = Graph()
    entrances = [right.vertex() for _ in range(count)]
    attachments = [cluster(right, ("a", 0), 6)]
    for x, entrance in enumerate(entrances):
        attachments.extend([entrance, cluster(right, ("a", x + 1), 6)])
    attachments.append(cluster(right, ("d", 0), terminal_size))
    right.root = right.comb(attachments)

    current = entrances
    comparators = []
    for end in reversed(range(1, count)):
        for i in range(end):
            next_layer = [right.vertex() for _ in current]
            for u, v in zip(current, next_layer):
                right.edge(u, v)
            right.edge(current[i], next_layer[i + 1])
            right.edge(current[i + 1], next_layer[i])
            comparators.append((i, current, next_layer))
            current = next_layer

    ports = []
    for y, outlet in enumerate(current):
        row = [right.vertex() for _ in range(count)]
        ports.append(row)
        pendant = [triple_leaf(right, triple) for triple in sorted(triples) if triple[1] == y]
        right.edge(outlet, right.comb(pendant + row))

    funnel_paths = {}
    for z in range(count):
        current = [row[z] for row in ports]
        merge_parents = {}
        while len(current) > 1:
            left_port, right_port, *current = current
            merge = right.vertex()
            right.edge(left_port, merge)
            right.edge(right_port, merge)
            merge_parents[left_port] = merge
            merge_parents[right_port] = merge
            current.append(merge)
        sink = current[0]
        pendant = [pair_leaf(right, pair) for pair in sorted(pairs) if pair[1] == z]
        right.edge(sink, right.comb(pendant))
        for y in range(count):
            child = ports[y][z]
            path = {}
            while child in merge_parents:
                parent = merge_parents[child]
                path[parent] = child
                child = parent
            funnel_paths[y, z] = path

    left.validate()
    right.validate()
    assert set(left.labels.values()) == set(right.labels.values())
    return left, right, weights, comparators, funnel_paths


def route(q, matching, comparators, funnels):
    count = 2 * q
    perfect_pairs = {i: q + i for i in range(q)} | {q + i: i for i in range(q)}
    outlets = {}
    for x, y, z in matching:
        perfect_pairs[x] = z
        perfect_pairs[q + z] = q + x
        outlets[x] = y
    missing_inputs = sorted(set(range(count)) - outlets.keys())
    unused_outlets = sorted(set(range(count)) - set(outlets.values()))
    outlets.update(zip(missing_inputs, unused_outlets))
    choices = {}
    tokens = [outlets[x] for x in range(count)]
    for i, current, next_layer in comparators:
        if tokens[i] > tokens[i + 1]:
            tokens[i], tokens[i + 1] = tokens[i + 1], tokens[i]
            choices[next_layer[i]] = current[i + 1]
            choices[next_layer[i + 1]] = current[i]
        else:
            choices[next_layer[i]] = current[i]
            choices[next_layer[i + 1]] = current[i + 1]
    assert tokens == list(range(count))
    for x, z in perfect_pairs.items():
        choices.update(funnels[outlets[x], z])
    return perfect_pairs, choices


def graft(outer, inner):
    grafted = Graph()
    image = {}
    for v in range(len(outer.children)):
        if v not in outer.labels:
            image[v] = grafted.vertex()
        else:
            block = {}
            for w in range(len(inner.children)):
                label = (outer.labels[v], inner.labels[w]) if w in inner.labels else None
                block[w] = grafted.vertex(label)
            for w, children in enumerate(inner.children):
                for child in children:
                    grafted.edge(block[w], block[child])
            image[v] = block[inner.root]
    for v, children in enumerate(outer.children):
        for child in children:
            grafted.edge(image[v], image[child])
    grafted.root = image[outer.root]
    grafted.validate()
    return grafted


def tree(order):
    graph = Graph()
    graph.root = graph.comb([graph.vertex(i) for i in order])
    return graph


def gall():
    graph = Graph()
    a, b, c = [graph.vertex(i) for i in range(3)]
    root, left, right, hybrid = [graph.vertex() for _ in range(4)]
    for u, v in [(root, left), (root, right), (left, a), (right, b), (left, hybrid),
                 (right, hybrid), (hybrid, c)]:
        graph.edge(u, v)
    graph.root = root
    return graph


def main():
    for triples in [set(), {(0, 0, 0)}]:
        q = 1
        left, right, weights, _, _ = reduction(q, triples, compact_guards=True)
        baseline = 6 * (2 * q + 1) + 2 * q + len(pair_family(q, triples)) + len(triples)
        assert optimum(left, right, weights) == baseline + len(triples)

    q = 2
    universe = list(product(range(q), repeat=3))
    families = [triples for triples in sublabels(universe)
                if all(sum(e[i] == x for e in triples) <= 3 for i in range(3) for x in range(q))]
    checked_routes = 0
    for triples in families:
        left, right, _, comparators, funnels = reduction(q, triples)
        for matching in sublabels(triples):
            if not is_matching(matching):
                continue
            pairs, choices = route(q, matching, comparators, funnels)
            retained = {label for label in left.labels.values() if isinstance(label[0], tuple)}
            retained.update(("m", triple) for triple in matching)
            retained.update(("b", pair) for pair in pairs.items())
            assert left.displayed(retained, {}) == right.displayed(retained, choices)
            checked_routes += 1

    pairs = [(tree([0, 1, 2]), tree([2, 0, 1])),
             (tree([2, 0, 1]), gall()), (gall(), tree([1, 2, 0])),
             (gall(), gall())]
    for outer, inner in product(pairs, repeat=2):
        assert optimum(graft(outer[0], inner[0]), graft(outer[1], inner[1])) == (
            optimum(*outer) * optimum(*inner)
        )

    print(json.dumps({"exhaustive_reductions": 2, "degree_three_families": len(families),
                      "explicit_matching_routes": checked_routes, "exhaustive_products": 16},
                     indent=2))


if __name__ == "__main__":
    main()
