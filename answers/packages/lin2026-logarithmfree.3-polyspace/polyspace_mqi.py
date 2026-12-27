"""Polynomial-space minimum quartet inconsistency for complete unweighted inputs."""

from argparse import ArgumentParser
from itertools import combinations, product
from math import comb, inf, prod
from pathlib import Path
import json


def leaves(tree):
    if tree is None:
        return frozenset()
    if isinstance(tree, int):
        return frozenset((tree,))
    return leaves(tree[0]) | leaves(tree[1])


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return (left, right) if min(leaves(left)) < min(leaves(right)) else (right, left)


def restrict(tree, retain):
    if tree is None or isinstance(tree, int):
        return tree if tree in retain else None
    return join(restrict(tree[0], retain), restrict(tree[1], retain))


def replace(tree, subtree, replacement):
    if leaves(tree) == subtree:
        return replacement
    if tree is None or isinstance(tree, int):
        return tree
    return join(replace(tree[0], subtree, replacement), replace(tree[1], subtree, replacement))


def rooted_trees(labels):
    """Streaming enumeration used for constant-size leaves of the recursion."""
    vertices = tuple(sorted(labels))
    if len(vertices) == 1:
        yield vertices[0]
        return
    first, rest = vertices[0], vertices[1:]
    for count in range(len(rest)):
        for extra in combinations(rest, count):
            side = frozenset((first, *extra))
            for left in rooted_trees(side):
                for right in rooted_trees(frozenset(vertices) - side):
                    yield (left, right)


def cluster_sets(tree):
    if tree is None:
        yield frozenset()
        return
    yield leaves(tree)
    if not isinstance(tree, int):
        for child in tree:
            yield from cluster_sets(child)


def balanced_clusters(atoms, restrictions):
    classes = [leaves(tree) for tree in restrictions]
    options = [tuple(cluster_sets(tree)) + (frozenset(),) for tree in restrictions]
    known = [set(group) for group in options]
    m = len(atoms)
    low, high = (m + 2) // 3, 2 * m // 3
    if prod(map(len, options)) < sum(comb(m, k) for k in range(low, high + 1)):
        candidates = (frozenset().union(*parts) for parts in product(*options))
    else:
        candidates = (frozenset(group) for k in range(low, high + 1) for group in combinations(sorted(atoms), k))
    for a in candidates:
        if low <= len(a) <= high and all(a & c in family for c, family in zip(classes, known)):
            yield a


def encode_quartets(data):
    labels = data["taxa"]
    if not labels or len(set(labels)) != len(labels):
        raise ValueError("Supply distinct taxon labels")
    labels_to_indices = {name: i for i, name in enumerate(labels)}
    table = {}
    for first, second, third, fourth in data["quartets"]:
        x, y, z, w = (1 << labels_to_indices[name] for name in (first, second, third, fourth))
        union = x | y | z | w
        if union.bit_count() != 4 or union in table:
            raise ValueError("Supply one split for every four distinct taxa")
        table[union] = min(x | y, z | w)
    if len(table) != comb(len(labels), 4):
        raise ValueError("The quartet table is incomplete")
    budget = data["budget"]
    if type(budget) is not int or budget < 0:
        raise ValueError("The budget must be a nonnegative integer")
    return labels, table, budget


def charge(left, right, quartets):
    """Score the (2,2,0), (2,1,1), and (1,2,1) quartet patterns."""
    score = 0
    for quartet, expected in quartets.items():
        a, b = quartet & left, quartet & right
        na, nb = a.bit_count(), b.bit_count()
        if na == 2 and nb in (1, 2):
            chosen = a
        elif nb == 2 and na == 1:
            chosen = b
        else:
            continue
        score += min(chosen, quartet ^ chosen) != expected
    return score


def tree_charge(tree, expansion, quartets):
    if isinstance(tree, int):
        return expansion[tree], 0
    left, cost_left = tree_charge(tree[0], expansion, quartets)
    right, cost_right = tree_charge(tree[1], expansion, quartets)
    return left | right, charge(left, right, quartets) + cost_left + cost_right


def merge(atoms, restrictions, quartets, stats=None):
    """Optimize a rooted merge with one streamed candidate at a time."""
    requirements = tuple(restrict(tree, leaves(tree)) for tree in restrictions if tree is not None)

    def optimize(expansion, requirements, depth):
        if stats is not None:
            stats["calls"] += 1
            stats["max_depth"] = max(stats["max_depth"], depth)
        labels = frozenset(expansion)
        requirements = tuple(tree for tree in requirements if tree is not None)
        best = inf, None
        if len(labels) <= 3:
            for tree in rooted_trees(labels):
                if all(restrict(tree, leaves(condition)) == condition for condition in requirements):
                    cost = tree_charge(tree, expansion, quartets)[1]
                    if cost < best[0]:
                        best = cost, tree
            return best
        placeholder = min(0, min(labels)) - 1
        represented = frozenset((placeholder,))
        for inside in balanced_clusters(labels, requirements):
            if stats is not None:
                stats["separators"] += 1
            inner_atoms = {leaf: expansion[leaf] for leaf in inside}
            inner_constraints = tuple(restrict(tree, inside) for tree in requirements)
            inner_cost, inner_tree = optimize(inner_atoms, inner_constraints, depth + 1)
            if inner_cost >= best[0]:
                continue
            outside = {leaf: weight for leaf, weight in expansion.items() if leaf not in inside}
            outside[placeholder] = sum(inner_atoms.values())
            outer_constraints = []
            for tree in requirements:
                intersection = leaves(tree) & inside
                outer_constraints.append(replace(tree, intersection, placeholder) if intersection else tree)
            outer_cost, outer_tree = optimize(outside, tuple(outer_constraints), depth + 1)
            if inner_cost + outer_cost < best[0]:
                best = inner_cost + outer_cost, replace(outer_tree, represented, inner_tree)
                if best[0] == 0:
                    return best
        return best

    return optimize(atoms, requirements, 1)


def expected_triplet(a, b, c, anchor, quartets):
    query = (1 << a) | (1 << b) | (1 << c) | (1 << anchor)
    chosen = quartets[query]
    return query ^ chosen if chosen & (1 << anchor) else chosen


def build_restriction(labels, anchor, quartets):
    if len(labels) == 1:
        return next(iter(labels))
    graph = {i: set() for i in labels}
    for a, b, c in combinations(labels, 3):
        m = expected_triplet(a, b, c, anchor, quartets)
        first, second = (i for i in (a, b, c) if m & (1 << i))
        graph[first].add(second)
        graph[second].add(first)
    unseen = set(labels)
    components = []
    while unseen:
        start = min(unseen)
        stack = [start]
        component = {start}
        unseen.remove(start)
        while stack:
            vertex = stack.pop()
            neighbors = graph[vertex] & unseen
            unseen.difference_update(neighbors)
            component.update(neighbors)
            stack.extend(neighbors)
        components.append(component)
    if len(components) != 2:
        return None
    left, right = (build_restriction(c, anchor, quartets) for c in components)
    return join(left, right) if left is not None and right is not None else None


def poly_mod(x, modulus):
    length = modulus.bit_length()
    while x.bit_length() >= length:
        x ^= modulus << (x.bit_length() - length)
    return x


def find_modulus(size):
    degree = size.bit_length() - 1
    factors = range(2, 1 << (degree // 2 + 1))
    for trial in range(size + 1, 2 * size, 2):
        if all(poly_mod(trial, candidate) for candidate in factors):
            return trial
    raise ArithmeticError("Could not find a field modulus")


def field_mul(x, y, size, modulus):
    value = 0
    while y:
        if y & 1:
            value ^= x
        y >>= 1
        x <<= 1
        if x & size:
            x ^= modulus
    return value


def color_partitions(vertices, p):
    m = len(vertices)
    h = 1
    while h ** 3 < p:
        h *= 2
    if h >= m:
        yield tuple(frozenset((i,)) for i in vertices)
        return
    q = 1 << (m - 1).bit_length()
    modulus = find_modulus(q)
    squares = [field_mul(x, x, q, modulus) for x in range(m)]
    for linear, quadratic in product(range(q), repeat=2):
        # The constant coefficient translates all initial colors and preserves the partition.
        colors = [(field_mul(linear, x, q, modulus) ^ field_mul(quadratic, square, q, modulus)) & (h - 1)
                  for x, square in enumerate(squares)]
        for count in range(h + 1):
            for repaired in combinations(range(m), count):
                unique = {index: h + position for position, index in enumerate(repaired)}
                groups = {}
                for index, vertex in enumerate(vertices):
                    groups.setdefault(unique.get(index, colors[index]), set()).add(vertex)
                yield tuple(frozenset(group) for group in groups.values())


def solve(size, quartets, budget):
    vertices = tuple(range(size))
    singleton_masks = {x: 1 << x for x in vertices}
    stats = {"colors": 0, "calls": 0, "max_depth": 0, "separators": 0}
    if size == 1:
        return 0, 0, None, stats
    if size <= 3 or budget >= len(quartets):
        tail = next(rooted_trees(vertices[1:]))
        return tree_charge(tail, singleton_masks, quartets)[1], tail, 0, stats
    p = 4 * budget // size
    for anchor in vertices:
        remaining = tuple(x for x in vertices if x != anchor)
        if p == 0:
            witness = build_restriction(remaining, anchor, quartets)
            if witness is not None:
                cost = tree_charge(witness, singleton_masks, quartets)[1]
                if cost <= budget:
                    return cost, witness, anchor, stats
            continue
        for partition in color_partitions(remaining, p):
            stats["colors"] += 1
            restrictions = tuple(build_restriction(group, anchor, quartets) for group in partition)
            if any(tree is None for tree in restrictions):
                continue
            cost, witness = merge({x: singleton_masks[x] for x in remaining}, restrictions, quartets, stats)
            if cost <= budget:
                assert tree_charge(witness, singleton_masks, quartets)[1] == cost
                return cost, witness, anchor, stats
    return None, None, None, stats


def labelled(tree, labels):
    if tree is None:
        return None
    if isinstance(tree, int):
        return labels[tree]
    return [labelled(child, labels) for child in tree]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        labels, table, budget = encode_quartets(json.loads(args.input.read_text()))
        score, tree, anchor, stats = solve(len(labels), table, budget)
        print(json.dumps({"feasible": tree is not None, "score": score,
                          "rooted_tree": labelled(tree, labels),
                          "anchor": None if anchor is None else labels[anchor],
                          "search": stats}, indent=2))
    except (ValueError, KeyError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
