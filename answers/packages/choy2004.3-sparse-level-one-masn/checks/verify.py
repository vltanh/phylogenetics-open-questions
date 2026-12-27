"""Compare a sparse MASN implementation with exhaustive switched-tree agreement."""
from dataclasses import dataclass
from itertools import combinations, product
import random


@dataclass
class State:
    label: int | None
    descents: tuple
    joins: tuple


def grammar(children, labels, root):
    """Input vertex numbers are in child-first order."""
    indegree = [0] * len(children)
    for descendants in children:
        for v in descendants:
            indegree[v] += 1

    pending = [None] * len(children)
    split = [None] * len(children)
    for u, descendants in enumerate(children):
        flags = [pending[v] for v in descendants if pending[v] is not None]
        if len(flags) == 2:
            assert flags[0] == flags[1]
            split[u] = flags[0]
        elif flags:
            pending[u] = flags[0]
        if indegree[u] == 2:
            assert pending[u] is None and split[u] is None
            pending[u] = u

    states = []
    full = [None] * len(children)
    trim = [None] * len(children)

    def add(label, moves, pairs):
        joins = tuple((a, b) for a, b in pairs if a is not None and b is not None)
        all_moves = list(moves) + [v for join in joins for v in join]
        descents = tuple(dict.fromkeys(v for v in all_moves if v is not None))
        states.append(State(label, descents, joins))
        return len(states) - 1

    for u, descendants in enumerate(children):
        if pending[u] is not None and u != pending[u]:
            clipped = tuple(trim[v] if pending[v] == pending[u] else full[v]
                            for v in descendants)
            trim[u] = add(None, clipped, [clipped] if len(clipped) == 2 else [])
        else:
            trim[u] = None
        moves = tuple(full[v] for v in descendants)
        if split[u] is not None:
            a, b = descendants
            pairs = [(full[a], trim[b]), (trim[a], full[b])]
        else:
            pairs = [moves] if len(moves) == 2 else []
        full[u] = add(labels.get(u), moves, pairs)

    return states, full[root]


def sparse_agreement(left, right, left_root, right_root):
    parents = [[] for _ in right]
    label_count = 1 + max((state.label for state in right if state.label is not None), default=-1)
    literal = [None] * label_count
    for v, state in enumerate(right):
        for child in state.descents:
            parents[child].append(v)
        if state.label is not None:
            literal[state.label] = v

    maximum_degree = max((len(s.descents) for s in left), default=0)
    empty = (0, None)
    cells = [[empty for _ in right] for _ in range(maximum_degree + 1)]
    stamps = [[0 for _ in right] for _ in cells]
    seen = [0 for _ in right]
    rows = []

    def reverse_search(seeds, stamp):
        finish = []
        for seed in seeds:
            stack = [(seed, False)]
            while stack:
                vertex, finished = stack.pop()
                if finished:
                    finish.append(vertex)
                elif seen[vertex] != stamp:
                    seen[vertex] = stamp
                    stack.append((vertex, True))
                    stack.extend((parent, False) for parent in parents[vertex])
        return reversed(finish)

    def joined(a, b):
        if a[0] == 0:
            return b
        if b[0] == 0:
            return a
        return a[0] + b[0], (a[1], b[1])

    for u, state in enumerate(left):
        stamp = u + 1
        seeds = []
        child_slot = {child: slot for slot, child in enumerate(state.descents, 1)}
        for child, slot in child_slot.items():
            for column, entry in rows[child]:
                cells[slot][column] = entry
                stamps[slot][column] = stamp
                seeds.append(column)
        if state.label is not None and state.label < label_count:
            match = literal[state.label]
            if match is not None:
                seeds.append(match)

        def cached(slot, column):
            return cells[slot][column] if stamps[slot][column] == stamp else empty

        row = []
        for v in reverse_search(seeds, stamp):
            other = right[v]
            best = (1, state.label) if state.label is not None and state.label == other.label else empty
            candidates = [best]
            candidates.extend(cached(slot, v) for slot in child_slot.values())
            candidates.extend(cached(0, child) for child in other.descents)
            for a, b in state.joins:
                for c, d in other.joins:
                    candidates.extend([
                        joined(cached(child_slot[a], c), cached(child_slot[b], d)),
                        joined(cached(child_slot[a], d), cached(child_slot[b], c)),
                    ])
            best = max(candidates, key=lambda entry: entry[0])
            assert best[0] > 0
            cells[0][v], stamps[0][v] = best, stamp
            row.append((v, best))
        rows.append(row)

    solution = next((entry for v, entry in rows[left_root] if v == right_root), empty)
    return solution, sum(map(len, rows))


def canonical(tree):
    if isinstance(tree, int):
        return str(tree)
    return "(" + ",".join(sorted(canonical(branch) for branch in tree)) + ")"


def all_switched_signatures(network, universe):
    children, labels, root = network
    predecessors = [[] for _ in children]
    for parent, descendants in enumerate(children):
        for child in descendants:
            predecessors[child].append(parent)
    hybrids = [v for v, options in enumerate(predecessors) if len(options) == 2]
    signatures = [set() for _ in range(len(universe) + 1)]

    for selected in product(*(predecessors[v] for v in hybrids)):
        removed = {
            (parent, v) for v, keep in zip(hybrids, selected)
            for parent in predecessors[v] if parent != keep
        }
        for cardinality in range(1, len(universe) + 1):
            for mask in combinations(universe, cardinality):
                trees = []
                for u, descendants in enumerate(children):
                    below = [trees[v] for v in descendants
                             if (u, v) not in removed and trees[v] is not None]
                    if labels.get(u) in mask:
                        trees.append(labels[u])
                    elif len(below) == 2:
                        trees.append(tuple(below))
                    else:
                        trees.append(next(iter(below), None))
                assert trees[root] is not None
                signatures[cardinality].add(canonical(trees[root]))
    return signatures


def random_network(keys, rng):
    children, labels = [], {}

    def node(*descendants):
        index = len(children)
        children.append(descendants)
        return index

    def build(group):
        if len(group) == 1:
            vertex = node()
            labels[vertex] = group[0]
            return vertex
        cut = rng.randrange(1, len(group))
        if rng.randrange(3) == 0:
            return node(build(group[:cut]), build(group[cut:]))
        bottom, side = group[:cut], group[cut:]
        if len(bottom) == 1 and rng.randrange(2):
            hybrid = node()
            labels[hybrid] = bottom[0]
        elif len(bottom) > 1 and rng.randrange(2):
            division = rng.randrange(1, len(bottom))
            hybrid = node(build(bottom[:division]), build(bottom[division:]))
        else:
            hybrid = node(build(bottom))
        if len(side) > 1 and rng.randrange(2) == 0:
            pivot = rng.randrange(1, len(side))
            left = node(build(side[:pivot]), hybrid)
            right = node(hybrid, build(side[pivot:]))
            return node(left, right)
        elbow = node(build(side), hybrid)
        return node(elbow, hybrid) if rng.randrange(2) else node(hybrid, elbow)

    return children, labels, build(list(keys))


def reachability(states):
    labels = []
    for state in states:
        below = set().union(*(labels[v] for v in state.descents))
        if state.label is not None:
            below.add(state.label)
        labels.append(below)
    return labels


def height(network):
    children, _, root = network
    heights = []
    for descendants in children:
        heights.append(max((heights[v] + 1 for v in descendants), default=0))
    return heights[root]


def check_pair(left, right, labels):
    a, x = grammar(*left)
    b, y = grammar(*right)
    (score, witness), active = sparse_agreement(a, b, x, y)
    oracle_left = all_switched_signatures(left, labels)
    oracle_right = all_switched_signatures(right, labels)
    want = max(i for i in range(1, len(labels) + 1) if oracle_left[i] & oracle_right[i])
    assert score == want
    assert canonical(witness) in (oracle_left[score] & oracle_right[score])
    assert active == sum(bool(q & r) for q in reachability(a) for r in reachability(b))
    assert active <= 16*len(labels)*(height(left)+1)*(height(right)+1)


def main():
    triangle = ([(), (), (0,), (1, 2), (3, 2)], {0: 1, 1: 0}, 4)
    cherry = ([(), (), (0, 1)], {0: 0, 1: 1}, 2)
    check_pair(triangle, cherry, [0, 1])
    rng = random.Random(1529)
    for count in range(2, 8):
        for _ in range(30):
            ordering = list(range(count))
            left = random_network(ordering, rng)
            rng.shuffle(ordering)
            right = random_network(ordering, rng)
            check_pair(left, right, list(range(count)))
    print("181 switched-network comparisons passed, including exact witnesses and support sizes.")


if __name__ == "__main__":
    main()
