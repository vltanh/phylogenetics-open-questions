"""Exact adaptive reconstruction from promised unordered <=6-leaf restrictions.

The algorithm sees only RestrictionOracle.__call__, never its hidden trees.
The graph/distance implementation at the bottom is a test oracle, not part of
the reconstruction algorithm. Labels are distinct nonnegative integers.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations
from typing import Callable, Iterable, Union

Tree = Union[int, tuple["Tree", "Tree"]]
Split = tuple[tuple[int, int], tuple[int, int]]


@dataclass(slots=True, eq=False)
class _Node:
    """Working node: no recursive hashing/equality; representative is cached."""
    left: "_FastTree"
    right: "_FastTree"
    representative: int


_FastTree = Union[int, _Node]


def _representative(t: _FastTree) -> int:
    return t if isinstance(t, int) else t.representative


def _join(a: _FastTree, b: _FastTree) -> _Node:
    ra, rb = _representative(a), _representative(b)
    return _Node(a, b, ra) if ra < rb else _Node(b, a, rb)


def _to_tuple(t: _FastTree) -> Tree:
    if isinstance(t, int):
        return t
    return (_to_tuple(t.left), _to_tuple(t.right))


def representative(t: Tree) -> int:
    while isinstance(t, tuple):
        t = t[0]
    return t


def join(a: Tree, b: Tree) -> Tree:
    return (a, b) if representative(a) < representative(b) else (b, a)


def leaves(t: Tree) -> frozenset[int]:
    if isinstance(t, int):
        return frozenset((t,))
    return leaves(t[0]) | leaves(t[1])


def split(a: int, b: int, c: int, d: int) -> Split:
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


@dataclass(frozen=True, order=True)
class RestrictedTree:
    labels: tuple[int, ...]
    quartets: tuple[Split, ...]

    def quartet(self, q: Iterable[int]) -> Split:
        q = tuple(sorted(q))
        if len(q) != 4 or not set(q) <= set(self.labels):
            raise ValueError("quartet is not contained in this restriction")
        for key, value in zip(combinations(self.labels, 4), self.quartets):
            if key == q:
                return value
        raise ValueError("missing quartet")


RestrictionOracle = Callable[[Iterable[int]], tuple[RestrictedTree, ...]]


def local(oracle: RestrictionOracle, q: Iterable[int]) -> tuple[RestrictedTree, ...]:
    q = tuple(sorted(q))
    if not 4 <= len(q) <= 6 or len(q) != len(set(q)):
        raise ValueError("all queries must have four to six distinct labels")
    response = oracle(q)
    if len(response) not in (1, 2) or any(t.labels != q for t in response):
        raise ValueError("response violates the promised restriction format")
    return response


def quartet_pair(oracle: RestrictionOracle, q: Iterable[int]) -> tuple[Split, ...]:
    q = tuple(sorted(q))
    return tuple(sorted({t.quartet(q) for t in local(oracle, q)}))


def transfer(oracle: RestrictionOracle, q: tuple[int, ...], r: tuple[int, ...],
             a: Split) -> Split:
    values = {t.quartet(r) for t in local(oracle, set(q) | set(r))
              if t.quartet(q) == a}
    if len(values) != 1:
        raise ValueError("joint restriction has no unique anchored matching")
    return next(iter(values))


class FoundAnchor(Exception):
    def __init__(self, q: tuple[int, ...], alternatives: tuple[Split, ...]):
        self.q, self.alternatives = q, alternatives


def insert(t: _FastTree, z: int, root: int,
           query: Callable[[tuple[int, ...]], Split]) -> _FastTree:
    """Insert z by walking one path, using at most (#leaves(t)-1) triples."""
    if isinstance(t, int):
        return _join(t, z)
    left, right = t.left, t.right
    a, b = _representative(left), _representative(right)
    resolution = query(tuple(sorted((root, a, b, z))))
    if tuple(sorted((a, z))) in resolution:
        return _join(insert(left, z, root, query), right)
    if tuple(sorted((b, z))) in resolution:
        return _join(left, insert(right, z, root, query))
    if tuple(sorted((a, b))) in resolution:
        return _join(t, z)
    raise ValueError("invalid quartet resolution")


def learn(labels: tuple[int, ...], root: int,
          query: Callable[[tuple[int, ...]], Split]) -> Tree:
    if not labels:
        raise ValueError("need at least one ingroup taxon")
    t: _FastTree = labels[0]
    for z in labels[1:]:
        t = insert(t, z, root, query)
    return _to_tuple(t)


def oriented_query(oracle: RestrictionOracle, root: int, anchor: FoundAnchor,
                   q: tuple[int, ...]) -> tuple[Split, Split]:
    """At most 12 raw queries; each response has at most six leaves."""
    q0 = anchor.q
    observed = quartet_pair(oracle, q)
    if len(observed) == 1:
        return observed[0], observed[0]
    if q == q0:
        return anchor.alternatives[0], anchor.alternatives[1]
    if len(set(q0) | set(q)) <= 6:
        path = (q0, q)
    else:
        a, b, c = sorted(set(q0) - {root})
        d, e, f = sorted(set(q) - {root})
        left = [(root, b, c, d), (root, a, c, d),
                (root, a, b, d), (a, b, c, d)]
        right = [(root, e, f, a), (root, d, f, a),
                 (root, d, e, a), (d, e, f, a)]
        left = [tuple(sorted(v)) for v in left]
        right = [tuple(sorted(v)) for v in right]
        li = next((i for i, r in enumerate(left) if len(quartet_pair(oracle, r)) == 2), None)
        if li is None:
            raise ValueError("five-leaf determinacy failed on the left")
        if li != 3:
            path = (q0, left[li], q)
        else:
            rj = next((j for j, r in enumerate(right) if len(quartet_pair(oracle, r)) == 2), None)
            if rj is None:
                raise ValueError("five-leaf determinacy failed on the right")
            path = (q0, right[rj], q) if rj != 3 else (q0, left[li], right[rj], q)
    # One joint query transports BOTH labels.  Avoid doubling the bound.
    current = anchor.alternatives
    for before, after in zip(path, path[1:]):
        response = local(oracle, set(before) | set(after))
        next_values = []
        for value in current:
            matched = {t.quartet(after) for t in response if t.quartet(before) == value}
            if len(matched) != 1:
                raise ValueError("ambiguous or inconsistent phase transport")
            next_values.append(next(iter(matched)))
        current = tuple(next_values)
    return current[0], current[1]


def disentangle(labels: Iterable[int], oracle: RestrictionOracle,
                root: int | None = None) -> tuple[Tree, Tree]:
    """Return the two rooted component trees, in arbitrary global order.

    Promise: every answer is exactly the unordered set of restrictions of
    the SAME one or two binary phylogenetic trees. This is not a recognizer
    for arbitrary inconsistent restriction tables.
    """
    labels = tuple(sorted(labels))
    if len(labels) < 3 or len(set(labels)) != len(labels):
        raise ValueError("need at least three distinct labels")
    root = labels[0] if root is None else root
    if root not in labels:
        raise ValueError("outgroup must be a taxon")
    ingroup = tuple(a for a in labels if a != root)

    def probe(q: tuple[int, ...]) -> Split:
        observed = quartet_pair(oracle, q)
        if len(observed) == 2:
            raise FoundAnchor(q, observed)
        return observed[0]

    try:
        t = learn(ingroup, root, probe)
        return t, t
    except FoundAnchor as anchor:
        # No cache is required for the O(n^2) bound or O(n) working space.
        first = learn(ingroup, root, lambda q: oriented_query(oracle, root, anchor, q)[0])
        second = learn(ingroup, root, lambda q: oriented_query(oracle, root, anchor, q)[1])
        return first, second


def distances(t: Tree, root: int = 0) -> dict[tuple[int, int], int]:
    """Test-only graph conversion and unweighted leaf distances."""
    graph: dict[int, list[int]] = {}
    next_internal = -1

    def connect(a: int, b: int):
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)

    def build(tree: Tree) -> int:
        nonlocal next_internal
        if isinstance(tree, int):
            graph.setdefault(tree, [])
            return tree
        node = next_internal
        next_internal -= 1
        connect(node, build(tree[0]))
        connect(node, build(tree[1]))
        return node

    connect(root, build(t))
    result = {}
    for source in sorted(leaves(t) | {root}):
        todo = [(source, -10**30, 0)]
        while todo:
            node, parent, depth = todo.pop()
            if node >= 0:
                result[source, node] = depth
            todo.extend((v, node, depth + 1) for v in graph[node] if v != parent)
    return result


class TreePairOracle:
    """Exact promised oracle used only in the independent validation suite."""
    def __init__(self, first: Tree, second: Tree, root: int = 0):
        if leaves(first) != leaves(second) or root in leaves(first):
            raise ValueError("the two trees must have the same ingroup labels")
        self.metrics = distances(first, root), distances(second, root)
        self.calls = 0
        self.max_size = 0
        self.cache = {}

    @staticmethod
    def quartet(metric, q: tuple[int, ...]) -> Split:
        a, b, c, d = q
        choices = [split(a, b, c, d), split(a, c, b, d), split(a, d, b, c)]
        weights = [sum(metric[pair] for pair in resolution) for resolution in choices]
        if weights.count(min(weights)) != 1:
            raise ValueError("nonbinary oracle tree")
        return choices[weights.index(min(weights))]

    def __call__(self, labels: Iterable[int]) -> tuple[RestrictedTree, ...]:
        q = tuple(sorted(labels))
        self.calls += 1
        self.max_size = max(self.max_size, len(q))
        if not 4 <= len(q) <= 6:
            raise ValueError("oracle query exceeds the allowed leaf limit")
        if q not in self.cache:
            self.cache[q] = tuple(sorted({RestrictedTree(q, tuple(self.quartet(m, v)
                for v in combinations(q, 4))) for m in self.metrics}))
        return self.cache[q]
