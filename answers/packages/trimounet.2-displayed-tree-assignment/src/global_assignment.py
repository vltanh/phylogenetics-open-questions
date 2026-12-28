"""Finite displayed-tree likelihoods, shared orientations and confidence sets.

Internal vertices have integer identifiers. Leaves carry distinct string labels.
A displayed topology is a nested tuple of child topologies or a leaf label.
An alignment consists of dictionaries from covered labels to finite states.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod

from assignment import bridge_components, switching


@dataclass(frozen=True)
class Display:
    tree: object
    parents: tuple

    def uses(self, arc):
        """Whether the incoming reticulation arc (parent, child) is selected."""
        return arc in self.parents


def _directed(edges, vertices, leaves, blocks):
    parents = {v: [] for v in vertices}
    children = {v: [] for v in vertices}
    for u, v in edges:
        parents[v].append(u)
        children[u].append(v)
    indegree = {v: len(ps) for v, ps in parents.items()}
    todo = [v for v in vertices if indegree[v] == 0]
    if len(todo) != 1:
        return None
    occupied = set()
    for v in todo:
        a, b = len(parents[v]), len(children[v])
        if v in leaves:
            if (a, b) != (1, 0):
                return None
        elif (a, b) == (2, 1):
            if blocks[v] in occupied:
                return None
            occupied.add(blocks[v])
        elif a not in (0, 1) or b < 2:
            return None
        for c in children[v]:
            indegree[c] -= 1
            if not indegree[c]:
                todo.append(c)
    if len(todo) != len(vertices):
        return None
    return {v: tuple(sorted(ps)) for v, ps in parents.items()}


def orientations(arcs, horizontal, labels):
    """Enumerate rooted level-1 completions of a simple partially directed graph.

    Each pair in horizontal can be directed either way. The remaining
    arcs have fixed directions. labels maps leaf names to vertex IDs.
    """
    arcs, horizontal = tuple(arcs), tuple(horizontal)
    edges = arcs + horizontal
    vertices = {x for a in edges for x in a}
    if (not vertices or any(type(x) is not int for x in vertices)
            or len({frozenset(a) for a in edges}) != len(edges)
            or any(len(set(a)) != 2 or len(a) != 2 for a in edges)):
        raise ValueError("simple edges between integer vertices required")
    leaves = set(labels.values())
    if (len(leaves) != len(labels) or not leaves <= vertices
            or not all(isinstance(name, str) for name in labels)):
        raise ValueError("unique labelled tips required")
    graph = {v: [] for v in vertices}
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    blocks = bridge_components(graph, min(vertices))
    result = {}
    for bits in product((0, 1), repeat=len(horizontal)):
        extra = tuple((v, u) if x else (u, v) for x, (u, v) in zip(bits, horizontal))
        parents = _directed(arcs + extra, vertices, leaves, blocks)
        if parents is not None:
            result[bits] = parents
    if not result:
        raise ValueError("no valid orientation")
    return result


def displayed_tree(parent, labels):
    """Suppress unary vertices, prune unlabeled tips and sort the children."""
    leaves = {v: name for name, v in labels.items()}
    children = {v: [] for v in parent}
    for v, u in parent.items():
        if u is not None:
            children[u].append(v)
    root, = [v for v, u in parent.items() if u is None]

    def tree(v):
        if v in leaves:
            return leaves[v]
        subs = tuple(sorted((a for a in map(tree, children[v]) if a is not None), key=repr))
        if not subs:
            return None
        return subs[0] if len(subs) == 1 else subs

    return tree(root)


def embeddings(arcs, horizontal, labels):
    """Keep distinct witnesses even when their displayed topologies agree."""
    candidates = {}
    for d, parents in orientations(arcs, horizontal, labels).items():
        hybrids = sorted(v for v, ps in parents.items() if len(ps) == 2)
        group = []
        for bits in product((0, 1), repeat=len(hybrids)):
            tree = switching(parents, dict(zip(hybrids, bits)))
            chosen = tuple((tree[v], v) for v in hybrids)
            group.append(Display(displayed_tree(tree, labels), chosen))
        candidates[d] = tuple(group)
    return candidates


def vertices(tree):
    yield tree
    if isinstance(tree, tuple):
        for child in tree:
            yield from vertices(child)


def _leaves(tree):
    labels = []
    for v in vertices(tree):
        if isinstance(v, str):
            labels.append(v)
        elif not isinstance(v, tuple) or len(v) < 2:
            raise ValueError("a topology needs strings or branching tuples")
    if len(set(labels)) != len(labels):
        raise ValueError("repeated label")
    return set(labels)


def _columns(data, labels, k):
    out = Counter()
    for x in data:
        if not set(x) <= labels or any(type(v) is not int or not 0 <= v < k for v in x.values()):
            raise ValueError("invalid labels or states")
        out[tuple(sorted(x.items()))] += 1
    return tuple((dict(x), count) for x, count in out.items())


def _joint(tree, site, root, kernel):
    """Pruning likelihood of a single partially observed column."""
    states = range(len(root))

    def given(v):
        if isinstance(v, str):
            return tuple(int(v not in site or site[v] == a) for a in states)
        terms = [(kernel[w], given(w)) for w in v]
        return tuple(prod(sum(row[a][b] * y[b] for b in states)
                          for row, y in terms) for a in states)

    return sum(w * y for w, y in zip(root, given(tree)))


def likelihood(tree, data, root, kernel):
    """The matrix for an edge is indexed by the subtree below that edge."""
    cols = _columns(data, _leaves(tree), len(root))
    return prod((_joint(tree, x, root, kernel) ** n for x, n in cols), start=Fraction(1))


def simplex_rows(k, m):
    """Strictly positive rational rows with denominator m."""
    if not 1 < k < m:
        raise ValueError("need 1 < alphabet size < denominator")
    for bars in combinations(range(1, m), k - 1):
        cuts = (0,) + bars + (m,)
        yield tuple(Fraction(b - a, m) for a, b in zip(cuts, cuts[1:]))


@dataclass(frozen=True)
class Model:
    """Choose a root law and an independent kernel per edge, shared across columns."""

    roots: tuple
    matrices: tuple
    ratio: Fraction = Fraction(1)

    def __post_init__(self):
        if not self.roots or not self.matrices:
            raise ValueError("empty parameter family")
        k = len(self.roots[0])
        if k < 2 or any(len(M) != k for M in self.matrices):
            raise ValueError("inconsistent state counts")
        if not 0 < self.ratio <= 1:
            raise ValueError("invalid approximation factor")
        for row in self.roots + tuple(r for M in self.matrices for r in M):
            if len(row) != k or sum(row) != 1 or any(
                    not isinstance(x, (int, Fraction)) or x <= 0 for x in row):
                raise ValueError("positive rational probability rows required")

    @classmethod
    def grid(cls, k, m):
        rows = tuple(simplex_rows(k, m))
        return cls(rows, tuple(product(rows, repeat=k)), Fraction(m - k, m))

    def profile(self, tree, data):
        labels = _leaves(tree)
        cols = _columns(data, labels, len(self.roots[0]))
        edges = tuple(vertices(tree))[1:]
        n = sum(count for _, count in cols)
        rho = self.ratio ** (n * (1 + len(edges)))
        size = len(self.roots) * len(self.matrices) ** len(edges)
        best = Fraction(0)
        for kernels in product(self.matrices, repeat=len(edges)):
            edge_map = dict(zip(edges, kernels))
            for pi in self.roots:
                value = prod((_joint(tree, x, pi, edge_map) ** count for x, count in cols),
                             start=Fraction(1))
                best = max(best, value)
        return Fit(best, rho, size)


@dataclass(frozen=True)
class Fit:
    value: Fraction
    rho: Fraction
    size: int

    def interval_ratio(self, other):
        """Lower and upper certificates on the profile ratio."""
        r = self.value / other.value
        return (r * other.rho, r / self.rho)


@dataclass
class AssignmentTable:
    displays: dict
    scores: tuple

    def optimize(self):
        """Return every best shared orientation and all its per-locus ties."""
        orientations = {}
        for d, group in self.displays.items():
            maxima = tuple(max(row[h.tree].value for h in group) for row in self.scores)
            hits = tuple(tuple(h for h in group if row[h.tree].value == value)
                         for row, value in zip(self.scores, maxima))
            orientations[d] = (prod(maxima, start=Fraction(1)), hits)
        value = max(v for v, _ in orientations.values())
        return value, {d: hits for d, (v, hits) in orientations.items() if v == value}

    def unconstrained(self, i):
        """Best fit and certificates for one locus with a free orientation."""
        row = self.scores[i]
        return Fit(max(f.value for f in row.values()), min(f.rho for f in row.values()),
                   sum(f.size for f in row.values()))

    def confidence(self, alpha):
        """Common orientations and sets of witnesses passing simultaneous bounds."""
        alpha = Fraction(alpha)
        if not 0 < alpha <= 1:
            raise ValueError("invalid simultaneous level")
        active = {}
        for d, group in self.displays.items():
            sets = []
            for i, row in enumerate(self.scores):
                opt = self.unconstrained(i)
                threshold = alpha * opt.value * opt.rho / (len(self.scores) * opt.size)
                sets.append(tuple(h for h in group if row[h.tree].value >= threshold))
            if all(sets):
                active[d] = tuple(sets)
        return active


def assign(displays, loci, model):
    """Profile every distinct topology once per locus."""
    if not displays or any(not group for group in displays.values()):
        raise ValueError("nonempty orientation and switching sets required")
    trees = {h.tree for group in displays.values() for h in group}
    if len({frozenset(_leaves(tree)) for tree in trees}) != 1:
        raise ValueError("label sets differ")
    def row(data):
        data = tuple(data)
        return {t: model.profile(t, data) for t in trees}
    return AssignmentTable(displays, tuple(row(locus) for locus in loci))


def usage(confidence, event):
    """Can the event be omitted everywhere? Can it occur at every locus?"""
    if not confidence:
        raise ValueError("no jointly feasible orientation")
    return tuple(any(all(any(event(d, h) == b for h in group) for group in groups)
                     for d, groups in confidence.items()) for b in (False, True))
