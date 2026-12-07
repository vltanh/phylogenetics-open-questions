#!/usr/bin/env python3
"""Exact synthetic checks for legal centre sampling and ordered PSA."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import factorial
from random import Random


def edge(u, v):
    return tuple(sorted((u, v)))


def adjacency(tree):
    neighbors = defaultdict(set)
    for u, v in tree:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def attach(tree, leaf, stem):
    u, v = stem
    joint = min(vertex for pair in tree for vertex in pair) - 1
    return (tree - {stem}) | {edge(u, joint), edge(v, joint), edge(leaf, joint)}


def all_trees(n):
    trees = [frozenset(edge(-1, leaf) for leaf in range(3))]
    for leaf in range(3, n):
        trees = [attach(tree, leaf, stem) for tree in trees for stem in sorted(tree)]
    return trees


def restriction(tree, labels):
    neighbors = adjacency(tree)
    for leaf in sorted(set(neighbors) - labels):
        if leaf < 0:
            continue
        joint, = neighbors.pop(leaf)
        neighbors[joint].remove(leaf)
        u, v = neighbors.pop(joint)
        for left, right in ((u, v), (v, u)):
            neighbors[left].remove(joint)
            neighbors[left].add(right)
    return frozenset(edge(u, v) for u in neighbors for v in neighbors[u])


def component(neighbors, v, parent):
    if v >= 0:
        return str(v)
    branches = sorted(component(neighbors, u, v) for u in neighbors[v] if u != parent)
    return '(' + ','.join(branches) + ')'


def forest(tree, center, depth):
    neighbors = adjacency(tree)
    inside, queue = set(center), deque((v, 0) for v in center)
    while queue:
        v, distance = queue.popleft()
        if distance < depth - 1:
            for u in neighbors[v]:
                if u < 0 and u not in inside:
                    inside.add(u)
                    queue.append((u, distance + 1))
    return tuple(sorted(component(neighbors, u, v)
                        for v in inside for u in neighbors[v] if u not in inside))


def centers(tree, kind):
    if kind == 'node':
        return [(v,) for v in sorted(adjacency(tree)) if v < 0]
    return [e for e in sorted(tree) if e[1] < 0]


def forest_counts(tree, kind, depth):
    return Counter(forest(tree, center, depth) for center in centers(tree, kind))


@cache
def slot(height, tips, ports):
    if height == 0:
        return int((tips, ports) in ((1, 0), (0, 1)))
    return int((tips, ports) == (1, 0)) + slots(height - 1, 2, tips, ports)


@cache
def slots(height, number, tips, ports):
    if number == 0:
        return int((tips, ports) == (0, 0))
    return sum(slot(height, i, j) * slots(height, number - 1, tips - i, ports - j)
               for i in range(tips + 1) for j in range(ports + 1))


def weighted(rng, options):
    target = rng.randrange(sum(weight for _, weight in options))
    for option, weight in options:
        if target < weight:
            return option
        target -= weight
    raise AssertionError('count and draw disagree')


def sample_slots(rng, height, number, tips, ports):
    if number == 0:
        assert tips == ports == 0
        return []
    i, j = weighted(rng, [
        ((i, j), slot(height, i, j) * slots(height, number - 1, tips - i, ports - j))
        for i in range(tips + 1) for j in range(ports + 1)
    ])
    if (i, j) in ((1, 0), (0, 1)):
        shape = 'tip' if i else 'port'
    else:
        shape = sample_slots(rng, height - 1, 2, i, j)
    return [shape] + sample_slots(rng, height, number - 1, tips - i, ports - j)


def graft_port_cherries(tree, tips, m):
    """Expand each labelled port to an outside cherry for an independent ball test."""
    result = tree
    outside = [str(i) for i in range(tips)]
    for port in range(tips, m):
        stem, = [e for e in result if port in e]
        new_leaf = port + m
        result = attach(result, new_leaf, stem)
        outside.append(f'({port},{new_leaf})' if str(port) < str(new_leaf)
                       else f'({new_leaf},{port})')
    return result, tuple(sorted(outside))


def sample_marked(rng, depth, kind, a, b):
    """Materialize a sampled ordered shape with independently permuted labels."""
    labels = {'tip': list(range(a)), 'port': list(range(a, a + b))}
    for group in labels.values():
        rng.shuffle(group)
    shape = sample_slots(rng, depth - 1, 3 if kind == 'node' else 4, a, b)
    tree, next_internal = set(), -3
    center = (-1,) if kind == 'node' else (-2, -1)
    if kind == 'branch':
        tree.add(center)

    def add(parent, part):
        nonlocal next_internal
        if isinstance(part, str):
            tree.add(edge(parent, labels[part].pop()))
            return
        v = next_internal
        next_internal -= 1
        tree.add(edge(parent, v))
        for child in part:
            add(v, child)

    for index, part in enumerate(shape):
        add(-1 if kind == 'node' or index < 2 else -2, part)
    return frozenset(tree), center


def character_score(tree, character):
    neighbors = adjacency(tree)

    def vector(v, parent):
        if v >= 0:
            return tuple(0 if s == character[v] else len(tree) + 1 for s in (0, 1))
        child_costs = [vector(u, v) for u in neighbors[v] if u != parent]
        return tuple(sum(min(cost[t] + (s != t) for t in (0, 1)) for cost in child_costs)
                     for s in (0, 1))

    return min(vector(min(neighbors), None))


def connector_score(tree, center, character):
    """Independent enumeration of centre states and minimum boundary messages."""
    neighbors = adjacency(tree)
    inside = set(center)

    def message(v, parent, state):
        if v >= 0:
            return int(state != character[v])
        return min(
            int(state != t) + sum(message(u, v, t) for u in neighbors[v] if u != parent)
            for t in (0, 1)
        )

    total = []
    for states in product((0, 1), repeat=len(center)):
        assignment = dict(zip(center, states))
        core_cost = sum(int(assignment[u] != assignment[v])
                        for u, v in tree if u in inside and v in inside)
        boundary_cost = sum(message(u, v, assignment[v])
                            for v in inside for u in neighbors[v] if u not in inside)
        total.append(core_cost + boundary_cost)
    return min(total)


def pluck_probability(tree, order):
    """Sequential weights depend on the original topology."""
    neighbors = adjacency(tree)
    weights = {v: 1 + (v % 2 == 0) * sum(u >= 0 for u in neighbors[next(iter(neighbors[v]))])
               for v in neighbors if v >= 0}
    probability = Fraction(1)
    for leaf in order:
        probability *= Fraction(weights[leaf], sum(weights.values()))
        del weights[leaf]
    return probability


def insertion_probability(tree, order):
    labels = {v for v in adjacency(tree) if v >= 0} - set(order)
    current = restriction(tree, labels)
    probability = Fraction(1)
    for leaf in order:
        labels.add(leaf)
        following = restriction(tree, labels)
        neighbors = adjacency(following)
        joint, = neighbors[leaf]
        u, v = neighbors[joint] - {leaf}
        chosen = edge(u, v)
        character = {i: i % 2 for i in labels}
        weights = {e: Fraction(1, 1 + character_score(attach(current, leaf, e), character))
                   for e in current}
        probability *= weights[chosen] / sum(weights.values())
        current = following
    return probability


if __name__ == '__main__':
    six = all_trees(6)
    cherries = frozenset(edge(u, v) for u, v in [
        (-4, -1), (-4, -2), (-4, -3), (-1, 0), (-1, 1),
        (-2, 2), (-2, 3), (-3, 4), (-3, 5),
    ])
    caterpillar = frozenset(edge(u, v) for u, v in [
        (-1, -2), (-2, -3), (-3, -4), (-1, 0), (-1, 2), (-2, 3),
        (-3, 5), (-4, 1), (-4, 4),
    ])
    global_forest = tuple(map(str, range(6)))
    assert forest_counts(cherries, 'node', 2)[global_forest] == 1
    assert not forest_counts(caterpillar, 'node', 2)[global_forest]
    print('PASS: six-leaf directional raw SNAP witness')

    for kind, initial in (('node', 3), ('branch', 4)):
        for m in range(initial, 7):
            trees = all_trees(m)
            multiplicity = 6 * 2**(m - 3) if kind == 'node' else 2**(m - 1)
            for a, depth in product(range(m + 1), range(1, 4)):
                b = m - a
                legal = 0
                for tree in trees:
                    grafted, target = graft_port_cherries(tree, a, m)
                    legal += sum(forest(grafted, c, depth) == target for c in centers(tree, kind))
                assert legal * multiplicity == slots(depth - 1, initial, a, b) * factorial(a) * factorial(b)
                if legal:
                    draw, center = sample_marked(Random(21), depth, kind, a, b)
                    grafted, target = graft_port_cherries(draw, a, m)
                    assert forest(grafted, center, depth) == target
    assert slots(1, 3, 6, 0) * factorial(6) // (6 * 2**3) == 15
    print('PASS: ordered-shape DP agrees with exhaustive marked grafts through six connector leaves')

    for kind, depth in product(('node', 'branch'), range(1, 4)):
        all_counts = [forest_counts(tree, kind, depth) for tree in six]
        per_forest = defaultdict(dict)
        for i, counts in enumerate(all_counts):
            for cut, count in counts.items():
                per_forest[cut][i] = count
        q = defaultdict(Fraction)
        for weights in per_forest.values():
            denominator = sum(weights.values()) * len(centers(six[0], kind))
            for (i, u), (j, v) in product(weights.items(), repeat=2):
                q[i, j] += Fraction(u * v, denominator)
        assert all(sum(q[i, j] for j in range(len(six))) == 1 for i in range(len(six)))
        assert all(q[i, j] == q[j, i] for i, j in q)
    print('PASS: full exact SNAP proposal matrices are stochastic and symmetric')

    for tree in six:
        for labels in product((0, 1), repeat=6):
            character = dict(enumerate(labels))
            whole_score = character_score(tree, character)
            assert all(connector_score(tree, c, character) == whole_score
                       for c in centers(tree, 'branch'))
    print('PASS: local parsimony scores equal full-tree scores for 6,720 synthetic cases')

    five = all_trees(5)
    orders = tuple(permutations(range(5), 2))
    p = {(i, a): pluck_probability(tree, a) for i, tree in enumerate(five) for a in orders}
    g = {(i, a): insertion_probability(tree, a) for i, tree in enumerate(five) for a in orders}
    for i in range(len(five)):
        assert sum(p[i, a] for a in orders) == 1
    for a in orders:
        assert sum(g[i, a] for i in range(len(five))) == 1
    def accepted(i, j):
        return sum(p[i, a] * g[j, a] * min(Fraction(1),
                   ((j + 1) * p[j, a] * g[i, a]) / ((i + 1) * p[i, a] * g[j, a]))
                   for a in orders)
    for i, j in combinations(range(len(five)), 2):
        assert (i + 1) * accepted(i, j) == (j + 1) * accepted(j, i)
    print('PASS: all traced PSA flows balance on five leaves with state-dependent pluck weights')
