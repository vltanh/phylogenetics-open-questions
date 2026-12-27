#!/usr/bin/env python3
"""Experimental counter and sampler for binary level-1 networks from dense binets.

Input JSON: {"taxa": ["a", "b", ...], "binets": [["a","b","T"],
["a","c","R"], ...]}. R means R(first; second), with the second taxon
below the binet's reticulation. Give exactly one observation per unordered pair.
Output uses arbitrary-precision integers. Full all-size correctness and uniformity
remain proposed: see docs/research-notes.tex and STATUS.md. The submission paper
covers structural lemmas only. Exhaustive finite checks are in checks/.
"""
from __future__ import annotations
import argparse
import json
import random
from dataclasses import dataclass
from functools import cache
from math import factorial
from typing import Any


class Incompatible(ValueError):
    """The observations are not a dense compatible binary level-1 binet set."""


@dataclass(frozen=True)
class Profile:
    kind: str
    children: tuple["Profile", ...] = ()
    label: int = -1


@cache
def tree_count(k: int) -> int:
    if k < 1:
        raise ValueError("A nonempty labelled tree is required")
    result = 1
    for i in range(1, k):
        result *= 2 * i - 1
    return result


def gall_count(k: int) -> int:
    if k < 1:
        raise ValueError("A gall must have at least one side attachment")
    return 2 ** (k - 1) * factorial(k)


def components(taxa: tuple[int, ...], relation: frozenset[tuple[int, int]],
               comparable: bool) -> list[tuple[int, ...]]:
    """Components of the comparability graph or its simple complement."""
    unseen = set(taxa)
    result = []
    while unseen:
        a = min(unseen)
        unseen.remove(a)
        component, pending = {a}, [a]
        while pending:
            a = pending.pop()
            new = {b for b in unseen
                   if (((a, b) in relation or (b, a) in relation) == comparable)}
            unseen -= new
            component |= new
            pending.extend(new)
        result.append(tuple(sorted(component)))
    return result


def recognize(taxa: tuple[int, ...], relation: frozenset[tuple[int, int]]) -> Profile:
    """Recognize the series-parallel relation and construct its reduced cotree.

    The pair labels are checked at every decomposition. This also rejects an
    asymmetric but nontransitive input; a separate cubic transitivity pass is
    unnecessary. The simple implementation takes O(n^3) time in the worst case.
    """
    if not taxa:
        raise Incompatible("At least one taxon is required")
    if len(taxa) == 1:
        return Profile("L", label=taxa[0])
    parallel = components(taxa, relation, True)
    if len(parallel) > 1:
        return Profile("P", tuple(recognize(c, relation) for c in parallel))
    serial = components(taxa, relation, False)
    if len(serial) == 1:
        raise Incompatible("A nontrivial induced block has neither decomposition")
    serial.sort(key=lambda c: sum((a, c[0]) in relation for a in taxa))
    for i in range(len(serial)):
        for j in range(i + 1, len(serial)):
            if not all((a, b) in relation and (b, a) not in relation
                       for a in serial[i] for b in serial[j]):
                raise Incompatible("The serial blocks are not completely ordered")
    return Profile("S", tuple(recognize(c, relation) for c in serial))


@cache
def interval_counts(children: tuple[Profile, ...]) -> tuple[tuple[int, ...], ...]:
    """All contiguous serial intervals, with intervals of length one included."""
    n = len(children)
    table = [[0] * n for _ in range(n)]
    for i, child in enumerate(children):
        table[i][i] = counts(child)[0]
    for length in range(2, n + 1):
        for i in range(n - length + 1):
            j = i + length - 1
            table[i][j] = counts(children[i])[1] * table[i + 1][j]
            table[i][j] += sum(table[i][k] * table[k + 1][j]
                               for k in range(i + 1, j))
    return tuple(tuple(row) for row in table)


@cache
def counts(profile: Profile) -> tuple[int, int]:
    """F(P): network realizations. H(P): unordered pairs of side forests."""
    if profile.kind == "L":
        return 1, 1
    if profile.kind == "P":
        product = 1
        for child in profile.children:
            product *= counts(child)[0]
        k = len(profile.children)
        return tree_count(k) * product, gall_count(k) * product
    if profile.kind == "S":
        f = interval_counts(profile.children)[0][-1]
        return f, f
    raise ValueError("Unknown profile constructor")


@cache
def reticulations(profile: Profile) -> int:
    return sum(reticulations(c) for c in profile.children) + (
        len(profile.children) - 1 if profile.kind == "S" else 0)


@cache
def unique(profile: Profile) -> bool:
    if profile.kind == "L":
        return True
    if not all(unique(c) for c in profile.children):
        return False
    if profile.kind == "P":
        return len(profile.children) == 2
    return len(profile.children) == 2 and profile.children[0].kind == "L"


# Network representation: ('L', taxon); ('T', child1, child2);
# ('R', side1 tuple, side2 tuple, bottom child). Internal tree-node children and
# gall sides are canonicalized; leaves remain labelled. These are the standard
# unique root components of rooted binary level-1 networks.
@cache
def leafset(network: tuple) -> frozenset[int]:
    if network[0] == "L":
        return frozenset([network[1]])
    if network[0] == "T":
        return leafset(network[1]) | leafset(network[2])
    return frozenset().union(*(leafset(c) for c in network[1] + network[2]),
                             leafset(network[3]))


def fork(a: tuple, b: tuple) -> tuple:
    if min(leafset(b)) < min(leafset(a)):
        a, b = b, a
    return "T", a, b


def canonical_sides(left: tuple, right: tuple) -> tuple[tuple, tuple]:
    """The first side is nonempty and contains the least high taxon."""
    if not left:
        if not right:
            raise ValueError("A gall needs a nonempty side attachment")
        return right, left
    if right and min(min(leafset(t)) for t in right) < min(min(leafset(t)) for t in left):
        return right, left
    return left, right


def gall(left: tuple, right: tuple, bottom: tuple) -> tuple:
    left, right = canonical_sides(left, right)
    return "R", left, right, bottom


@cache
def relation_of(network: tuple) -> frozenset[tuple[int, int]]:
    if network[0] == "L":
        return frozenset()
    if network[0] == "T":
        return relation_of(network[1]) | relation_of(network[2])
    side = network[1] + network[2]
    high = frozenset().union(*(leafset(c) for c in side))
    low = leafset(network[3])
    return frozenset().union(*(relation_of(c) for c in side),
                             relation_of(network[3]),
                             ((a, b) for a in high for b in low))


def node_paths(tree: tuple, path: tuple[int, ...] = ()) -> list[tuple[int, ...]]:
    result = [path]
    if tree[0] == "T":
        result += node_paths(tree[1], path + (1,))
        result += node_paths(tree[2], path + (2,))
    return result


def insert_leaf(tree: tuple, path: tuple[int, ...], label: int) -> tuple:
    if not path:
        return fork(tree, ("L", label))
    if path[0] == 1:
        return fork(insert_leaf(tree[1], path[1:], label), tree[2])
    return fork(tree[1], insert_leaf(tree[2], path[1:], label))


def sample_tree(k: int, rng: random.Random) -> tuple:
    tree = ("L", 0)
    for label in range(1, k):
        tree = insert_leaf(tree, rng.choice(node_paths(tree)), label)
    return tree


def sample_forest_pair(k: int, rng: random.Random) -> tuple[tuple, tuple]:
    """Uniform unordered pair of rooted-tree lists on k distinct labels.

    Inserting the largest label in a tree edge or in a list gap gives exactly
    2*k extensions at stage k, each with a unique deletion inverse.
    """
    sides: tuple[tuple, tuple] = ((("L", 0),), ())
    for label in range(1, k):
        slots = []
        for side, forest in enumerate(sides):
            for j, tree in enumerate(forest):
                slots += [("edge", side, j, path) for path in node_paths(tree)]
            slots += [("gap", side, j, ()) for j in range(len(forest) + 1)]
        assert len(slots) == 2 * (label + 1)
        kind, side, index, path = rng.choice(slots)
        changed = [list(sides[0]), list(sides[1])]
        if kind == "edge":
            changed[side][index] = insert_leaf(changed[side][index], path, label)
        else:
            changed[side].insert(index, ("L", label))
        sides = canonical_sides(tuple(changed[0]), tuple(changed[1]))
    return sides


def substitute(tree: tuple, children: list[tuple]) -> tuple:
    if tree[0] == "L":
        return children[tree[1]]
    return fork(substitute(tree[1], children), substitute(tree[2], children))


def weighted_choice(weights: list[int], rng: random.Random) -> int:
    ticket = rng.randrange(sum(weights))
    for i, weight in enumerate(weights):
        if ticket < weight:
            return i
        ticket -= weight
    raise AssertionError("Positive integer weights must select an outcome")


def sample_sides(profile: Profile, rng: random.Random) -> tuple[tuple, tuple]:
    if profile.kind != "P":
        return (sample(profile, rng),), ()
    skeleton = sample_forest_pair(len(profile.children), rng)
    realized = [sample(c, rng) for c in profile.children]
    sides = tuple(tuple(substitute(t, realized) for t in forest) for forest in skeleton)
    return canonical_sides(*sides)


def sample(profile: Profile, rng: random.Random) -> tuple:
    if profile.kind == "L":
        return "L", profile.label
    if profile.kind == "P":
        return substitute(sample_tree(len(profile.children), rng),
                          [sample(c, rng) for c in profile.children])
    table, children = interval_counts(profile.children), profile.children

    def interval(i: int, j: int) -> tuple:
        if i == j:
            return sample(children[i], rng)
        weights = [counts(children[i])[1] * table[i + 1][j]]
        weights += [table[i][k] * table[k + 1][j] for k in range(i + 1, j)]
        cut = i + weighted_choice(weights, rng)
        if cut == i:
            left, right = sample_sides(children[i], rng)
        else:
            left, right = (interval(i, cut),), ()
        return gall(left, right, interval(cut + 1, j))

    return interval(0, len(children) - 1)


def as_dag(network: tuple, labels: list[str]) -> dict[str, Any]:
    arcs, leaves = [], {}
    next_id = 0

    def new() -> int:
        nonlocal next_id
        result = next_id
        next_id += 1
        return result

    def visit(node: tuple) -> int:
        root = new()
        if node[0] == "L":
            leaves[str(root)] = labels[node[1]]
        elif node[0] == "T":
            arcs.extend((root, visit(child)) for child in node[1:])
        else:
            retic = new()
            arcs.append((retic, visit(node[3])))
            for forest in node[1:3]:
                current = root
                for child in forest:
                    following = new()
                    arcs.append((current, following))
                    arcs.append((following, visit(child)))
                    current = following
                arcs.append((current, retic))
        return root

    root = visit(network)
    return {"root": root, "vertices": next_id, "arcs": arcs, "leaf_labels": leaves}


def read_instance(data: dict[str, Any]) -> tuple[list[str], frozenset[tuple[int, int]]]:
    labels = data["taxa"]
    if not labels or len(set(labels)) != len(labels):
        raise Incompatible("Taxa must be a nonempty list of distinct labels")
    lookup = {a: i for i, a in enumerate(labels)}
    seen, relation = set(), set()
    for first, second, kind in data["binets"]:
        if first not in lookup or second not in lookup or first == second:
            raise Incompatible("Every binet needs two distinct listed taxa")
        a, b = lookup[first], lookup[second]
        pair = frozenset([a, b])
        if pair in seen:
            raise Incompatible("More than one binet was supplied for a pair")
        seen.add(pair)
        if kind == "R":
            relation.add((a, b))
        elif kind != "T":
            raise Incompatible("Binet type must be T or R")
    if len(seen) != len(labels) * (len(labels) - 1) // 2:
        raise Incompatible("The binet collection is not dense")
    return labels, frozenset(relation)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON instance")
    parser.add_argument("--samples", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    try:
        with open(args.input, encoding="utf8") as stream:
            labels, relation = read_instance(json.load(stream))
        profile = recognize(tuple(range(len(labels))), relation)
        output = {"compatible": True, "realizations": counts(profile)[0],
                  "reticulations": reticulations(profile), "unique": unique(profile)}
        if args.samples < 0:
            raise ValueError("The number of samples cannot be negative")
        rng = random.Random(args.seed)
        output["samples"] = [as_dag(sample(profile, rng), labels)
                             for _ in range(args.samples)]
    except (Incompatible, KeyError, TypeError, ValueError) as exc:
        output = {"compatible": False, "reason": str(exc)}
    output["verification"] = "experimental; full fibre-count theorem remains open"
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
