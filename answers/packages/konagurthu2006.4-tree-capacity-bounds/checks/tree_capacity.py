"""Budget-preserving incremental alignment with edge and pair capacities."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations
from math import inf
from types import MappingProxyType

GAP = "-"


def nonempty_subsets(indices):
    indices = tuple(indices)
    for k in range(1, len(indices) + 1):
        yield from combinations(indices, k)


@dataclass(frozen=True)
class Piece:
    leaves: tuple
    resources: frozenset
    column_cost: object


class Objective:
    """Fixed edge matrices and optional fixed leaf-pair matrices, all nonnegative.

    Tree matrices use (parent state, child state) keys. Input leaves are indexed
    0, ..., n-1. The empty edge set selects weighted sum-of-pairs only.
    """

    def __init__(self, rows, alphabet, edges=(), pair_terms=None):
        self.rows = tuple(row if isinstance(row, str) else tuple(row) for row in rows)
        self.states = (*alphabet, GAP)
        self.leaves = tuple(range(len(self.rows)))
        self.edges = tuple((parent, child, MappingProxyType(dict(matrix)))
                           for parent, child, matrix in edges)
        self.pair_terms = MappingProxyType({pair: MappingProxyType(dict(matrix))
                                            for pair, matrix in (pair_terms or {}).items()})
        self.descendants = {}
        self.order = ()
        self._pieces = {}
        if len(self.leaves) < 2 or len(set(self.states)) != len(self.states):
            raise ValueError("use at least two rows and a distinct gap state")
        if any(symbol not in self.states or symbol == GAP for row in self.rows for symbol in row):
            raise ValueError("input contains an undeclared residue")
        for matrix in [weight for _, _, weight in self.edges] + list(self.pair_terms.values()):
            if matrix[GAP, GAP] != 0 or any(matrix[a, b] < 0 for a in self.states for b in self.states):
                raise ValueError("nonnegative costs and zero gap-gap cost required")
        if any(i not in self.leaves or j not in self.leaves or i >= j for i, j in self.pair_terms):
            raise ValueError("pair terms require increasing distinct leaf indices")
        if self.edges:
            self._set_tree()

    def _set_tree(self):
        children = {}
        indegree = Counter(child for _, child, _ in self.edges)
        vertices = {v for a, b, _ in self.edges for v in (a, b)}
        roots = vertices - indegree.keys()
        if len(roots) != 1 or max(indegree.values()) != 1:
            raise ValueError("edge list must describe one directed rooted tree")
        for parent, child, _ in self.edges:
            children.setdefault(parent, []).append(child)
        if vertices - children.keys() != set(self.leaves):
            raise ValueError("tree leaves must match row indices")
        root = next(iter(roots))
        if len(children[root]) < 2:
            raise ValueError("root must have at least two children")
        order = [root]
        for node in order:
            order.extend(children.get(node, ()))
        if len(order) != len(vertices):
            raise ValueError("tree must be connected")
        self.order = tuple(order)
        for v in reversed(order):
            if v in children:
                self.descendants[v] = frozenset().union(*(self.descendants[c] for c in children[v]))
            else:
                self.descendants[v] = frozenset((v,))

    def piece(self, leaves):
        leaves = tuple(leaves)
        if leaves not in self._pieces:
            self._pieces[leaves] = self._make_piece(leaves)
        return self._pieces[leaves]

    def _make_piece(self, leaves):
        selected = set(leaves)
        edge_ids = tuple(index for index, (_, child, _) in enumerate(self.edges)
                         if self.descendants[child] & selected and selected - self.descendants[child])
        pair_ids = tuple(pair for pair in combinations(sorted(leaves), 2) if pair in self.pair_terms)
        resources = frozenset([("edge", ix) for ix in edge_ids] +
                              [("pair", pair) for pair in pair_ids])
        children = {}
        active = set()
        for index in edge_ids:
            parent, child, matrix = self.edges[index]
            children.setdefault(parent, []).append((child, matrix))
            active.update((parent, child))
        postorder = tuple(v for v in reversed(self.order) if v in active)
        positions = {leaf: index for index, leaf in enumerate(leaves)}

        @lru_cache(maxsize=4096)
        def column_cost(pattern):
            cost = sum(self.pair_terms[i, j][pattern[positions[i]], pattern[positions[j]]]
                       for i, j in pair_ids)
            if not postorder:
                return cost
            values = {}
            for vertex in postorder:
                if vertex in positions:
                    value = pattern[positions[vertex]]
                    values[vertex] = {letter: 0 if letter == value else inf
                                      for letter in self.states}
                else:
                    values[vertex] = {
                        letter: sum(min(values[child][target] + matrix[letter, target]
                                        for target in self.states)
                                    for child, matrix in children.get(vertex, ()))
                        for letter in self.states
                    }
            return cost + min(values[postorder[-1]].values())

        return Piece(leaves, resources, column_cost)

    def score(self, path):
        cost = 0
        used = [0] * len(self.rows)
        objective = self.piece(self.leaves)
        for moves in path:
            if not moves or tuple(sorted(set(moves))) != moves:
                raise ValueError("each column must be a sorted nonempty tuple")
            if moves[-1] >= len(self.rows) or moves[0] < 0:
                raise ValueError("column names an unknown row")
            pattern = []
            for leaf, seq in enumerate(self.rows):
                if leaf in moves:
                    if used[leaf] == len(seq):
                        raise ValueError("incumbent overconsumes a row")
                    pattern.append(seq[used[leaf]])
                    used[leaf] += 1
                else:
                    pattern.append(GAP)
            cost += objective.column_cost(tuple(pattern))
        if tuple(used) != tuple(map(len, self.rows)):
            raise ValueError("incumbent must consume every row")
        return cost


def column_step(rows, point, advancing):
    following = tuple(x + (i in advancing) for i, x in enumerate(point))
    pattern = tuple(row[x] if i in advancing else GAP for i, (row, x) in enumerate(zip(rows, point)))
    return following, pattern


@dataclass
class ProjectedTable:
    piece: Piece
    forward: dict
    through: dict
    path: tuple
    optimum: object

    def projection(self, shared):
        values = {}
        positions = tuple(self.piece.leaves.index(i) for i in shared)
        for x, bound in self.through.items():
            key = tuple(x[i] for i in positions)
            values[key] = min(values.get(key, inf), bound)
        return values


def evaluate(objective, piece, budget, lower):
    """Enumerate reachable surviving prefixes in lexicographic topological order."""
    rows = tuple(objective.rows[i] for i in piece.leaves)
    start, goal = (0,) * len(rows), tuple(map(len, rows))
    queue = [start]
    forward = {start: 0}
    predecessor = {}
    denied = set()
    order = []

    def outgoing(x):
        available = (i for i, (j, end) in enumerate(zip(x, goal)) if j < end)
        for moves in nonempty_subsets(available):
            y, pattern = column_step(rows, x, moves)
            yield y, moves, pattern

    while queue:
        x = heappop(queue)
        order.append(x)
        for y, moves, pattern in outgoing(x):
            if y in denied:
                continue
            if y not in forward and lower(y) > budget:
                denied.add(y)
                continue
            candidate = forward[x] + piece.column_cost(pattern)
            if candidate <= budget and candidate < forward.get(y, inf):
                if y not in forward:
                    heappush(queue, y)
                forward[y] = candidate
                predecessor[y] = x, moves

    reverse = {goal: 0} if goal in forward else {}
    for x in reversed(order):
        if x == goal:
            continue
        good = (piece.column_cost(pattern) + reverse[y]
                for y, _, pattern in outgoing(x) if y in reverse)
        suffix = min(good, default=inf)
        if suffix < inf:
            reverse[x] = suffix
    through = {x: forward[x] + suffix for x, suffix in reverse.items()}

    path = []
    point = goal
    if goal in forward:
        while point != start:
            point, moves = predecessor[point]
            path.append(tuple(piece.leaves[i] for i in moves))
    return ProjectedTable(piece, forward, through, tuple(reversed(path)),
                          forward.get(goal, inf))


def validate_packing(pack):
    counts = Counter()
    for table, weight in pack:
        if weight <= 0:
            raise ValueError("packing terms must have positive weights")
        for resource in table.piece.resources:
            counts[resource] += weight
    if any(weight > 1 for weight in counts.values()):
        raise ValueError("packing exceeds a resource capacity")


def uniform_packing(tables):
    loads = Counter(resource for atlas in tables for resource in atlas.piece.resources)
    denominator = max(loads.values(), default=1)
    return tuple((table, Fraction(1, denominator)) for table in tables)


def make_lower(whose, packings):
    """All earlier pieces may contribute through their shared coordinates."""
    positions = {i: j for j, i in enumerate(whose)}
    reused = {}
    packed = []
    for pack in packings:
        validate_packing(pack)
        summands = []
        for table, weight in pack:
            key = id(table)
            if key not in reused:
                shared = tuple(i for i in table.piece.leaves if i in positions)
                reused[key] = (table, tuple(positions[i] for i in shared), table.projection(shared))
            _, matrix_indices, projected = reused[key]
            summands.append((matrix_indices, projected, weight))
        packed.append(tuple(summands))

    def lower(x):
        return max((sum(weight * projected.get(tuple(x[i] for i in slots), inf)
                        for slots, projected, weight in pack) for pack in packed),
                   default=0)

    return lower


def left_justified(rows):
    return tuple(tuple(i for i, row in enumerate(rows) if index < len(row))
                 for index in range(max(map(len, rows))))


def incremental(objective, incumbent=None, max_projection=3):
    """Compute up to max_projection-sized shadows with a common global budget."""
    if max_projection < 1:
        raise ValueError("at least one projection level required")
    incumbent = left_justified(objective.rows) if incumbent is None else incumbent
    budget = objective.score(incumbent)
    packings = []
    tables = {}
    top = objective.leaves
    for size in range(2, min(max_projection, len(top) - 1) + 1):
        layer = []
        for leaves in combinations(top, size):
            lower = make_lower(leaves, packings)
            table = evaluate(objective, objective.piece(leaves), budget, lower)
            tables[leaves] = table
            layer.append(table)
        packings.extend(((table, Fraction(1)),) for table in layer)
        packings.append(uniform_packing(layer))
    answer = evaluate(objective, objective.piece(top), budget, make_lower(top, packings))
    return answer, tables, budget


def unit_cost(alphabet, gap=1):
    states = (*alphabet, GAP)
    return {(a, b): 0 if a == b else (gap if GAP in (a, b) else 1)
            for a in states for b in states}


def fair_proportion(row_count, root, edges):
    """Split each branch length equally among its descendant input leaves."""
    children = {}
    for parent, child, length in edges:
        if length < 0:
            raise ValueError("branch lengths must be nonnegative")
        children.setdefault(parent, []).append((child, Fraction(length)))
    weights = [Fraction(0)] * row_count

    seen = set()

    def visit(v):
        if v in seen or v not in children and not 0 <= v < row_count:
            raise ValueError("branches must make a tree on the designated leaves")
        seen.add(v)
        if v not in children:
            return [v]
        touched = []
        for child, length in children[v]:
            leaves = visit(child)
            for i in leaves:
                weights[i] += length / len(leaves)
            touched.extend(leaves)
        return touched

    if sorted(visit(root)) != list(range(row_count)) or not children.keys() <= seen:
        raise ValueError("root and branches must span all input labels")
    return tuple(weights)



def shift_pair_terms(pair_terms, lengths):
    """Shift signed substitution/gap costs by an alignment-independent offset."""
    shifted = {}
    offset = 0
    for (i, j), matrix in pair_terms.items():
        if matrix[GAP, GAP] != 0:
            raise ValueError("ordinary pair projection requires zero gap-gap cost")
        amount = max(0, -min(matrix.values()))
        shifted[i, j] = {(a, b): value + amount * ((a != GAP) + (b != GAP))
                         for (a, b), value in matrix.items()}
        offset += amount * (lengths[i] + lengths[j])
    return shifted, offset
