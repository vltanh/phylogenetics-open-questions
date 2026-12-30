"""Certified all-row cuts for the quasi-affine sum-of-pairs objective."""

from dataclasses import dataclass
from itertools import combinations, product
from math import inf, prod

from quasi_affine_core import Instance, incremental, step, tables


class BestPartners:
    """Retain the cheapest two observations with different partner labels."""

    def __init__(self):
        self.best = (inf, None)
        self.second = (inf, None)

    def offer(self, label, value):
        if value >= self.second[0]:
            return
        if label == self.best[1]:
            self.best = min(self.best, (value, label), key=lambda entry: entry[0])
        elif value < self.best[0]:
            self.second = self.best
            self.best = value, label
        else:
            self.second = value, label

    def without(self, label):
        return self.second[0] if self.best[1] == label else self.best[0]


@dataclass
class PairAvoidance:
    optimum: int
    partners: list
    required: dict

    def loss(self, left, right):
        return self.partners[left].without(right) - self.optimum

    def require_loss(self, left, right):
        return self.required[left, right] - self.optimum


def avoidance(pair, required=()):
    """Build every avoid-match query in one forward/backward pair traversal."""
    forward, backward = tables(pair, allow_reset=False)
    optimum = min(forward[pair.lengths])
    entries = [BestPartners() for _ in pair.rows[0]]
    required = set(required)
    required_costs = {}
    # In every path one edge consumes this left residue. Its partner label
    # is the contemporaneous right position, or -1 if absent.
    for left, right in product(range(pair.lengths[0]), range(pair.lengths[1] + 1)):
        x = left, right
        for q in ((1, 3) if right < pair.lengths[1] else (1,)):
            partner = right if q == 3 else -1
            y = step(x, q)
            cost = min(value + pair.cost(x, p, q) for p, value in enumerate(forward[x]))
            complete = cost + backward[y][q]
            entries[left].offer(partner, complete)
            if q == 3 and x in required:
                required_costs[x] = complete
    return PairAvoidance(optimum, entries, required_costs)


def mincut(capacity):
    """Return a global undirected min-cut by maximum-adjacency contractions."""
    graph = [list(row) for row in capacity]
    vertices = list(range(len(graph)))
    best = inf
    while len(vertices) > 1:
        weights = dict.fromkeys(vertices, 0)
        remaining = set(vertices)
        previous = None
        for _ in vertices:
            node = max(remaining, key=lambda i: (weights[i], -i))
            remaining.remove(node)
            if not remaining:
                best = min(best, weights[node])
                for other in vertices:
                    if other != previous and other != node:
                        graph[previous][other] += graph[node][other]
                        graph[other][previous] = graph[previous][other]
                vertices.remove(node)
                break
            previous = node
            for other in remaining:
                weights[other] += graph[node][other]
    return best


def partition_loss(avoid, require):
    """Exact least joint loss over all nontrivial row partitions."""
    size = 1 << len(avoid)
    inside_avoid = [0] * size
    inside_require = [0] * size
    for subset in range(1, size):
        pivot = subset & -subset
        first = pivot.bit_length() - 1
        rest = subset ^ pivot
        inside_avoid[subset] = inside_avoid[rest]
        inside_require[subset] = inside_require[rest]
        while rest:
            other = rest & -rest
            second = other.bit_length() - 1
            inside_avoid[subset] += avoid[first][second]
            inside_require[subset] += require[first][second]
            rest ^= other

    full = size - 1
    optimum = [0] * size
    for subset in range(1, size):
        pivot = subset & -subset
        available = subset ^ pivot
        rest = available
        best = inf
        while True:
            block = rest | pivot
            if subset != full or block != full:
                remainder = subset ^ block
                crossing = inside_avoid[subset] - inside_avoid[block] - inside_avoid[remainder]
                best = min(best, inside_require[block] + crossing + optimum[remainder])
            if rest == 0:
                break
            rest = (rest - 1) & available
        optimum[subset] = best
    return optimum[full]


@dataclass(frozen=True)
class Anchor:
    """Bounds on the pair loss for an alignment that omits a full column.

    joint_loss is the bound used by the certificate. It can equal the cheaper
    mincut_loss when that value suffices to certify the column.
    """

    column: int
    residue_indices: tuple
    mincut_loss: int
    joint_loss: int
    largest_pair_loss: int
    incumbent_slack: int

    @property
    def certified(self):
        return self.joint_loss > self.incumbent_slack


def anchor_candidates(instance, incumbent):
    """Return all full incumbent columns with their certified loss bounds."""
    if instance.k < 2:
        raise ValueError("at least two aligned rows required")
    if any(q <= 0 or q >= instance.size for q in incumbent):
        raise ValueError("incumbent must contain only productive column masks")
    if any(instance.opening[i][j] < 0 for i in range(instance.k)
           for j in range(instance.k) if i != j):
        raise ValueError("gap-opening costs must be nonnegative")
    ub = instance.score(incumbent)
    full = instance.size - 1
    if full not in incumbent:
        return []
    candidates = []
    x = (0,) * instance.k
    for column, q in enumerate(incumbent):
        if q == full:
            candidates.append((column, x))
        x = step(x, q)

    pairs = {
        (i, j): avoidance(instance.project((i, j)), ((x[i], x[j]) for _, x in candidates))
        for i, j in combinations(range(instance.k), 2)
    }
    slack = ub - sum(part.optimum for part in pairs.values())
    assert slack >= 0
    results = []
    for column, x in candidates:
        avoid = [[0] * instance.k for _ in range(instance.k)]
        require = [[0] * instance.k for _ in range(instance.k)]
        for (i, j), part in pairs.items():
            avoid[i][j] = avoid[j][i] = part.loss(x[i], x[j])
            require[i][j] = require[j][i] = part.require_loss(x[i], x[j])
        cheap = mincut(avoid)
        joint = cheap
        if cheap <= slack and any(any(row) for row in require):
            joint = partition_loss(avoid, require)
        results.append(Anchor(column, x, cheap, joint, max(map(max, avoid)), slack))

    return results


def restrict_to_box(instance, lower, upper):
    return Instance(tuple(row[begin:end] for row, begin, end in zip(instance.rows, lower, upper)),
                    instance.opening, instance.extension, instance.substitution)


@dataclass(frozen=True)
class Result:
    cost: int
    alignment: tuple
    certificates: tuple
    block_lengths: tuple

    @property
    def block_volume(self):
        return sum(prod(length + 1 for length in block) for block in self.block_lengths)


def solve(instance, incumbent, block_solver=incremental):
    """Certify incumbent cuts and solve each block to optimality for the same objective.

    A custom block_solver must return an optimum and an attaining alignment.
    """
    approved = tuple(anchor for anchor in anchor_candidates(instance, incumbent)
                     if anchor.certified)
    full = instance.size - 1
    start = (0,) * instance.k
    first_col = 0
    path = []
    blocks = []
    for anchor in (*approved, None):
        finish = anchor.residue_indices if anchor is not None else instance.lengths
        next_col = anchor.column if anchor is not None else len(incumbent)
        block = restrict_to_box(instance, start, finish)
        blocks.append(block.lengths)
        if start != finish:
            _, local, *_ = block_solver(block, incumbent[first_col:next_col])
            path.extend(local)
        if anchor is not None:
            path.append(full)
            start = step(finish, full)
            first_col = next_col + 1
    return Result(instance.score(path), tuple(path), approved, tuple(blocks))
