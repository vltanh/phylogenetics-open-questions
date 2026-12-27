"""Compare separator scores and witnesses with full tables and exhaustive parent choices."""

from itertools import combinations, product
import random

from agreement import Compressed, encode, full_agreement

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


def random_network(keys, rng):
    children, labels = [], {}

    def node(*row):
        i = len(children)
        children.append(tuple(row))
        return i

    def branch(a, b):
        return node(a, b) if rng.randrange(2) else node(b, a)

    def arm(root, group):
        while group:
            k = rng.randint(1, min(len(group), 2))
            root = branch(root, build(group[:k]))
            group = group[k:]
        return root

    def build(group):
        if len(group) == 1:
            x = node()
            labels[x] = group[0]
            return x
        cut = rng.randrange(1, len(group))
        if rng.randrange(3) == 0:
            return branch(build(group[:cut]), build(group[cut:]))
        h = build(group[:cut])
        if rng.randrange(2):
            h = node(h)
        j = rng.randrange(cut, len(group)+1)
        return branch(arm(h, group[cut:j]), arm(h, group[j:]))

    root = build(list(keys))
    if rng.randrange(4) == 0:
        root = node(root)
    return children, labels, root


def comb(keys):
    children = [()]
    labels = {0: keys[0]}
    root = 0
    for key in keys[1:]:
        leaf = len(children)
        labels[leaf] = key
        children.append(())
        children.append((leaf, root))
        root = leaf+1
    return children, labels, root


def long_gall(keys):
    children = [()]
    labels = {0: keys[0]}
    a = b = 0
    for key in keys[1:]:
        leaf = len(children)
        labels[leaf] = key
        children.append(())
        children.append((a, leaf))
        a, b = b, leaf+1
    children.append((a, b))
    return children, labels, len(children)-1


def tower(keys):
    children, labels, root = [()], {0: keys[0]}, 0
    for key in keys[1:]:
        a = len(children)
        labels[a] = key
        children.extend([(), (a, root), (a+1, root)])
        root = a+2
    return children, labels, root


def assert_descriptors(network, side):
    children, labels, root = network
    code = side.code
    n = len(children)
    below = []
    exits = []
    for u, row in enumerate(children):
        below.append({u}.union(*(below[x] for x in row)))
        exits.append({u} if side.marks[2*u] else set().union(*(exits[x] for x in row)))
        assert len(exits[u]) <= 1
    assert len(below[root]) == n
    ranks = [sum(u in s for s in below) for u in range(n)]
    assert ranks == code.ranks
    jumps = sum(ranks[t]-ranks[s] for s, row in enumerate(children) for t in row)
    assert jumps <= 4*n
    assert len(side.seeds)*side.b <= 4*n and len(side.ports)*side.b <= 32*n
    areas = []
    for u, h in enumerate(code.targets):
        areas.extend([below[u], below[u]-below[h] if h is not None else set()])
    for u, item in enumerate(code.states):
        moves = [v for child in children[u//2] for v in (2*child, 2*child+1)
                 if areas[v] and areas[v] <= areas[u]]
        joins = [(a, b) for a, b in product(moves, repeat=2)
                 if a//2 != b//2 and areas[a].isdisjoint(areas[b])]
        assert tuple(moves) == item.descents and tuple(joins) == item.joins
        assert item.label == (labels.get(u//2) if areas[u] else None)
        assert {x//2 for x in side.front[u]} <= exits[u//2]
    for a, s in enumerate(code.states):
        if a % 2 and code.targets[a//2] is None:
            assert not s.descents and not s.joins and s.label is None
    for group in side.locals:
        assert len(group) == len(set(group)) <= 4*side.b


def check_pair(left, right, widths, exhaustive=True):
    a, b = encode(left), encode(right)
    dense = full_agreement(a.states, b.states)
    score = dense[a.root][b.root][0]
    (sparse, tree), active = sparse_agreement(a.states, b.states, a.root, b.root)
    assert sparse == score
    sa, sb = reachability(a.states), reachability(b.states)
    assert active == sum(bool(q & r) for q in sa for r in sb)
    labels = list(range(len(left[1])))
    assert active <= 16*len(labels)*(height(left)+1)*(height(right)+1)
    if exhaustive:
        lc = all_switched_signatures(left, labels)
        rc = all_switched_signatures(right, labels)
        oracle = max(i for i in range(1, len(labels)+1) if lc[i] & rc[i])
        assert oracle == score
        assert canonical(tree) in lc[score] & rc[score]
    crossed = False
    for width in widths:
        cut = Compressed(left, right, width)
        assert_descriptors(left, cut.left)
        assert_descriptors(right, cut.right)
        assert cut.result[0] == score
        if exhaustive:
            assert canonical(cut.result[1]) in lc[score] & rc[score]
        touched_during_evaluation = cut.crossed > 0
        for u, z, entry in cut.expand():
            assert dense[u][z][0] == entry[0], (left, right, width, u, z, entry, dense[u][z])
        crossed |= touched_during_evaluation
    return crossed


def main():
    triangle = ([(), (), (0,), (1, 2), (3, 2)], {0: 1, 1: 0}, 4)
    cherry = ([(), (), (0, 1)], {0: 0, 1: 1}, 2)
    assert not any(set(row) == {0, 1} for row in triangle[0])
    cases = [(triangle, cherry), (comb([0]), comb([0])),
             (tower(range(6)), long_gall(list(reversed(range(6))))),
             (comb(range(7)), comb(list(reversed(range(7)))))]
    touched = False
    for left, right in cases:
        touched |= check_pair(left, right, [None, 1, 2, 3, 4, 8])
    rng = random.Random(1529)
    for count in range(2, 8):
        for _ in range(30):
            ordering = list(range(count))
            left = random_network(ordering, rng)
            rng.shuffle(ordering)
            right = random_network(ordering, rng)
            touched |= check_pair(left, right, [None, 2, 4])
    for count in (12, 23, 47):
        order = list(range(count))
        for factory in (long_gall, comb, tower):
            left = factory(order)
            rng.shuffle(order)
            right = random_network(order, rng)
            touched |= check_pair(left, right, [None, 3, 7, count], exhaustive=False)
    assert touched, "The crossed option must strictly improve a lookup."
    ordered = list(range(240))
    deep = Compressed(comb(ordered), comb(ordered))
    assert deep.result[0] == len(ordered)
    assert deep.retained*2 < len(deep.left.marks)*len(deep.right.marks)
    print("Separator geometry, retained and implicit scores, sparse support and switched witnesses agree.")


if __name__ == "__main__":
    main()
