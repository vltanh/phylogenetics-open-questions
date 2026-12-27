"""Enumerate binary parents of quartet constraints, rooted at a distinguished leaf."""
from itertools import combinations, product
from typing import NamedTuple


class Task(NamedTuple):
    leaves: frozenset
    anchored: tuple
    exceptions: tuple


def prepare(taxa, quartets, anchor):
    taxa = frozenset(taxa)
    if anchor not in taxa or len(taxa) < 3:
        raise ValueError("A parent needs at least three distinct labels, including the anchor")
    anchored, exceptions = [], []
    def canonical(q):
        a, b, c, d = q
        left, right = sorted((sorted((a, b)), sorted((c, d))))
        return tuple(left + right)

    for a, b, c, d in sorted({canonical(q) for q in quartets}):
        if len({a, b, c, d}) != 4 or not {a, b, c, d} <= taxa:
            raise ValueError("Quartets need four different taxa in the ground set")
        if anchor in (a, b):
            anchored.append((c, d, b if a == anchor else a))
        elif anchor in (c, d):
            anchored.append((a, b, d if c == anchor else c))
        else:
            exceptions.append((((a, b, c), (a, b, d)), ((c, d, a), (c, d, b))))
    return Task(taxa - {anchor}, tuple(anchored), tuple(exceptions))


def buildable(leaves, triples):
    if len(leaves) < 2:
        return True
    neighbours = {x: set() for x in leaves}
    for a, b, c in triples:
        neighbours[a].add(b)
        neighbours[b].add(a)
    unseen = set(leaves)
    while unseen:
        node = unseen.pop()
        part = {node}
        todo = [node]
        while todo:
            additions = neighbours[todo.pop()] & unseen
            part.update(additions)
            unseen.difference_update(additions)
            todo.extend(additions)
        if part == leaves:
            return False
        inside = [q for q in triples if all(i in part for i in q)]
        if not buildable(part, inside):
            return False
    return True


def compatible(task, extra):
    for choices in product(*task.exceptions):
        triples = list(task.anchored) + list(extra)
        for chosen in choices:
            triples.extend(chosen)
        if buildable(task.leaves, triples):
            return True
    return False


def least(tree):
    return tree if isinstance(tree, int) else least(tree[0])


def join(left, right):
    return (left, right) if least(left) < least(right) else (right, left)


def insert(tree, x):
    yield join(tree, x)
    if isinstance(tree, tuple):
        left, right = tree
        for child in insert(left, x):
            yield join(child, right)
        for child in insert(right, x):
            yield join(left, child)


def rooted_triples(tree):
    if isinstance(tree, int):
        return (tree,), []
    left, rleft = rooted_triples(tree[0])
    right, rright = rooted_triples(tree[1])
    triples = rleft + rright
    for side, other in ((left, right), (right, left)):
        triples.extend((a, b, c) for a, b in combinations(side, 2) for c in other)
    return left + right, triples


def parents(taxa, quartets, anchor):
    """Yield each binary tree once as its rooted topology after removing the anchor.

    Labels are distinct integers, and each quartet (a,b,c,d) denotes ab|cd.
    Stop after two yields to decide uniqueness.
    """
    task = prepare(taxa, quartets, anchor)
    order = sorted(task.leaves)

    def expand(tree, count):
        if not compatible(task, rooted_triples(tree)[1]):
            return
        if count == len(order):
            yield tree
            return
        for candidate in insert(tree, order[count]):
            yield from expand(candidate, count + 1)

    yield from expand(join(*order[:2]), 2)
