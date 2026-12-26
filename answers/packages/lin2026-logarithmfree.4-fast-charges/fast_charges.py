"""Precompute exact quartet charges for the disjoint-class merge in complete MQI."""

from argparse import ArgumentParser
from itertools import combinations, product
from math import comb, inf, prod
from pathlib import Path
import json


ABSENT = -1
LEFT, RIGHT, BOTH = range(3)


class ClassTree:
    def __init__(self, tree):
        self.children = []
        self.intervals = []
        self.depths = []
        self.split_slot = {}
        self.leaf_node = {}
        self.leaf_order = {}
        self.pair_lca = {}

        def visit(vertex, depth):
            start = len(self.leaf_order)
            if isinstance(vertex, int):
                node = len(self.children)
                self.leaf_node[vertex] = node
                self.leaf_order[vertex] = start
                children = None
                taxa = (vertex,)
            else:
                left, leaves_left = visit(vertex[0], depth + 1)
                right, leaves_right = visit(vertex[1], depth + 1)
                node = len(self.children)
                children = left, right
                for a, b in product(leaves_left, leaves_right):
                    self.pair_lca[min(a, b), max(a, b)] = node
                slot = len(self.split_slot)
                self.split_slot[left, right] = slot
                self.split_slot[right, left] = slot + 1
                taxa = leaves_left + leaves_right
            self.children.append(children)
            self.intervals.append((start, len(self.leaf_order)))
            self.depths.append(depth)
            return node, taxa

        self.root, _ = visit(tree, 0)

    def contains(self, node, leaf):
        left, right = self.intervals[node]
        return left <= self.leaf_order[leaf] < right

    def lca(self, leaf_set):
        if len(leaf_set) == 1:
            return self.leaf_node[leaf_set[0]]
        pairs = (self.pair_lca[min(a, b), max(a, b)] for a, b in combinations(leaf_set, 2))
        return min(pairs, key=self.depths.__getitem__)

    def encode_term(self, left, right):
        node = self.lca(left + right)
        if not right:
            return LEFT, node
        if not left:
            return RIGHT, node
        a, b = self.children[node]
        if all(self.contains(a, p) for p in left) and all(self.contains(b, p) for p in right):
            return BOTH, self.split_slot[a, b]
        if all(self.contains(b, p) for p in left) and all(self.contains(a, p) for p in right):
            return BOTH, self.split_slot[b, a]
        return None

    def choices(self, state):
        if state == ABSENT:
            return ((ABSENT, ABSENT),)
        children = self.children[state]
        side = ((state, ABSENT), (ABSENT, state))
        return side if children is None else side + (children, children[::-1])


class Table:
    def __init__(self, code, classes):
        self.axes = tuple((kind, classes[i]) for i, kind in code)
        self.size = tuple(len(tree.split_slot) if kind == BOTH else len(tree.children)
                          for kind, tree in self.axes)
        self.strides = tuple(prod(self.size[i + 1:]) for i in range(len(self.axes)))
        self.values = [0] * prod(self.size)

    def add(self, coord, coefficient):
        index = sum(a * b for a, b in zip(coord, self.strides))
        self.values[index] += coefficient

    def accumulate(self):
        for (kind, tree), size, stride in zip(self.axes, self.size, self.strides):
            if kind == BOTH:
                continue
            for vertex, children in enumerate(tree.children):
                if children is None:
                    continue
                left, right = children
                for start in range(0, len(self.values), size * stride):
                    for offset in range(start, start + stride):
                        self.values[offset + vertex * stride] += (
                            self.values[offset + left * stride] + self.values[offset + right * stride]
                        )

    def score(self, code, transition):
        index = 0
        for (i, kind), stride, (_, tree) in zip(code, self.strides, self.axes):
            left, right = transition[i]
            if kind == BOTH:
                if left == ABSENT or right == ABSENT:
                    return 0
                local = tree.split_slot[left, right]
            else:
                local = left if kind == LEFT else right
                if local == ABSENT:
                    return 0
            index += local * stride
        return self.values[index]


def expanded_terms(first, second):
    # Eight cubic terms surviving a (2, 1, 1) or (1, 2, 1) assignment.
    for pair, other_pair in ((first, second), (second, first)):
        for y in other_pair:
            yield pair, (y,), 1
            yield (y,), pair, 1
    for y in first + second:
        rest = tuple(leaf for leaf in first + second if leaf != y)
        yield rest, (y,), -1
        yield (y,), rest, -1
    yield first, second, -3
    yield second, first, -3


class ChargeIndex:
    def __init__(self, classes, quartets):
        self.classes = tuple(classes)
        owner = {leaf: i for i, tree in enumerate(self.classes) for leaf in tree.leaf_node}
        self.tables = {}
        self.term_updates = 0
        for scope, observed in quartets.items():
            a, b, c, d = scope
            for left, right in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
                if min(left, right) == observed:
                    continue
                for mark_left, mark_right, coeff in expanded_terms(left, right):
                    groups = {}
                    if any(leaf not in owner for leaf in mark_left + mark_right):
                        continue
                    for side, marks in enumerate((mark_left, mark_right)):
                        for leaf in marks:
                            pair = groups.setdefault(owner[leaf], [[], []])
                            pair[side].append(leaf)
                    code, coords = [], []
                    for i, (local_left, local_right) in sorted(groups.items()):
                        entry = self.classes[i].encode_term(tuple(local_left), tuple(local_right))
                        if entry is None:
                            break
                        kind, loc = entry
                        code.append((i, kind))
                        coords.append(loc)
                    else:
                        key = tuple(code)
                        if key not in self.tables:
                            self.tables[key] = Table(key, self.classes)
                        self.tables[key].add(coords, coeff)
                        self.term_updates += 1
        for table in self.tables.values():
            table.accumulate()

    def charge(self, transition):
        return sum(table.score(code, transition) for code, table in self.tables.items())


def transition_bound(classes):
    sizes = [len(tree.leaf_node) for tree in classes]
    return (prod(6 * k - 3 for k in sizes) - 2 * prod(2 * k for k in sizes) + 1) // 2


def transitions(classes, state):
    axes = [tree.choices(pos) for tree, pos in zip(classes, state)]
    first = next((i for i, position in enumerate(state) if position != ABSENT), None)
    if first is None:
        return
    axes[first] = axes[first][::2]
    for transition in product(*axes):
        if all(a == ABSENT for a, _ in transition) or all(b == ABSENT for _, b in transition):
            continue
        yield transition


def optimize(forest, table):
    classes = tuple(ClassTree(tree) for tree in forest)
    index = ChargeIndex(classes, table)
    axes = [range(ABSENT, len(tree.children)) for tree in classes]
    period = [prod(len(axis) for axis in axes[i + 1:]) for i in range(len(axes))]
    buckets = [[] for _ in range(sum(len(tree.leaf_node) for tree in classes) + 1)]

    def state_index(state):
        return sum((value + 1) * stride for value, stride in zip(state, period))

    for state in product(*axes):
        size = sum(tree.intervals[pos][1] - tree.intervals[pos][0]
                   for tree, pos in zip(classes, state) if pos != ABSENT)
        buckets[size].append(state)
    values = [inf] * prod(map(len, axes))
    choices = [None] * len(values)
    evaluated = 0
    for size, states in enumerate(buckets):
        for state in states:
            offset = state_index(state)
            if size <= 1:
                values[offset] = 0
                continue
            for split in transitions(classes, state):
                evaluated += 1
                left, right = zip(*split)
                score = values[state_index(left)] + values[state_index(right)] + index.charge(split)
                if score < values[offset]:
                    values[offset] = score
                    choices[offset] = left, right

    def witness(state):
        if choices[state_index(state)] is None:
            return next(leaf for tree, pos in zip(classes, state) for leaf, leaf_node in tree.leaf_node.items()
                        if leaf_node == pos)
        return tuple(witness(child) for child in choices[state_index(state)])

    root = tuple(tree.root for tree in classes)
    bound = transition_bound(classes)
    assert bound == evaluated
    return values[state_index(root)], witness(root), {
        "states": len(values), "evaluated_transitions": evaluated,
        "tables": len(index.tables), "stored_coefficients": sum(len(t.values) for t in index.tables.values()),
        "quartets": len(table), "coefficient_updates": index.term_updates,
    }


def read_input(data):
    labels = data["taxa"]
    if len(set(labels)) != len(labels) or len(labels) < 4:
        raise ValueError("Provide at least four distinct taxa")
    by_name = {label: i for i, label in enumerate(labels)}
    anchor = by_name[data["anchor"]]

    def parse(tree):
        if isinstance(tree, str):
            return by_name[tree], [by_name[tree]]
        if len(tree) != 2:
            raise ValueError("Each restriction must be a rooted binary tree")
        a, leaves_a = parse(tree[0])
        b, leaves_b = parse(tree[1])
        return (a, b), leaves_a + leaves_b

    forest = []
    assigned = []
    for tree in data["forest"]:
        rooted, occurrences = parse(tree)
        forest.append(rooted)
        assigned.extend(occurrences)
    if sorted(assigned) != [i for i in range(len(labels)) if i != anchor]:
        raise ValueError("The restriction classes must partition all taxa except the anchor")
    table = {}
    for a, b, c, d in data["quartets"]:
        pair, complement = sorted((by_name[a], by_name[b])), sorted((by_name[c], by_name[d]))
        scope = tuple(sorted(pair + complement))
        if len(set(scope)) != 4 or scope in table:
            raise ValueError("Provide exactly one topology per four-taxon subset")
        table[scope] = tuple(min(pair, complement))
    if len(table) != comb(len(labels), 4):
        raise ValueError("The input quartet table is incomplete")
    return labels, forest, table


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        labels, forest, table = read_input(data)
        score, tree, stats = optimize(forest, table)
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))

    def labelled(subtree):
        return labels[subtree] if isinstance(subtree, int) else [labelled(t) for t in subtree]

    print(json.dumps({"score": score, "rooted_tree": labelled(tree), "anchor": data["anchor"],
                      "statistics": stats}, indent=2))


if __name__ == "__main__":
    main()
