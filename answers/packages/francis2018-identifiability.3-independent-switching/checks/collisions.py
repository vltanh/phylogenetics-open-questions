"""All collision systems for a pair of distinct tree-child networks.

Use graph edge sets as in networks.py. Fresh subsets and rate coordinates
refer to the topological reticulation order returned by assignment_data.
The arithmetic is exact. Running time may grow exponentially or faster.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import prod

from algebraic import matches, same_value
from exceptions import add, product as multiply
from networks import assignment_data, canonical, unpack


def bits(n):
    return tuple(product((0, 1), repeat=n))


def profile(distances):
    return {i: tuple(row[i] for row in distances.values())
            for i in next(iter(distances.values()))}


def conditional_polynomials(graph, k, power):
    """Prune every resolution with common edge fidelity T**power."""
    parents, _, leaves, root, depth = unpack(graph)
    order, _, _ = assignment_data(graph)
    if k < 2 or power < 1:
        raise ValueError("Expected at least two letters and positive integral power.")
    same = (Q(1, k),) + (Q(0),)*(power-1) + (Q(k-1, k),)
    other = (Q(1, k),) + (Q(0),)*(power-1) + (Q(-1, k),)
    weights = [[same if x == y else other for y in range(k)] for x in range(k)]
    rows = {}
    for b in bits(len(order)):
        parent = {v: next(iter(parents[v])) for v in depth if v != root}
        for v, decision in zip(order, b, strict=True):
            parent[v] = sorted(parents[v], key=lambda x: (depth[x], x), reverse=True)[decision]
        row = []
        for pattern in product(range(k), repeat=len(leaves)):
            at = {v: [(Q(1),)]*k for v in depth}
            for i, letter in zip(sorted(leaves), pattern, strict=True):
                at[i] = [(Q(1),) if x == letter else () for x in range(k)]
            for v in sorted(depth, key=depth.get, reverse=True):
                if v == root:
                    continue
                for c in range(k):
                    total = reduce(add, (multiply(weights[c][x], at[v][x]) for x in range(k)), ())
                    at[parent[v]][c] = multiply(at[parent[v]][c], total)
            row.append(multiply((Q(1, k),), reduce(add, at[root], ())))
        rows[b] = tuple(row)
    return rows


def masked(rows, fresh):
    groups = defaultdict(list)
    for b, row in rows.items():
        key = tuple(x for i, x in enumerate(b) if not fresh[i])
        groups[key].append(row)
    def average(group):
        return tuple(multiply((Q(1, len(group)),), reduce(add, column, ()))
                     for column in zip(*group, strict=True))

    return tuple(average(groups[x]) for x in sorted(groups))


def row_matching(x, left, y, right):
    """Return the unique permutation on the two persistent cubes, or None."""
    if len(left) != len(right):
        return None
    result = []
    for row in left:
        hits = [j for j, other in enumerate(right)
                if all(same_value(x, p, y, q) for p, q in zip(row, other, strict=True))]
        if not hits:
            return None
        if len(hits) != 1 or hits[0] in result:
            raise ValueError("The conditional rows are not separated.")
        result.append(hits[0])
    return tuple(result)


def walsh_matrix(permutation):
    """Signed incidence rows apply both modulo two and over the reals."""
    n = len(permutation)
    if not n or n & (n-1) or sorted(permutation) != list(range(n)):
        raise ValueError("Expected a permutation on a Boolean cube.")
    d = n.bit_length() - 1
    masks = bits(d)
    chars = [[(-1)**((a & x).bit_count()) for x in range(n)] for a in range(n)]
    result = []
    for a in range(n):
        for b in range(n):
            overlap = sum(chars[a][x]*chars[b][permutation[x]] for x in range(n))
            if overlap and (a or b):
                result.append(masks[a] + tuple(-i for i in masks[b]))
    return tuple(result)


def satisfied(matrix, left, right):
    """Compare selected bias products exactly, avoiding numerical logarithms."""
    rates = tuple(map(Q, (*left, *right)))
    if len(left) != len(right) or any(not 0 <= p <= 1 or p == Q(1, 2) for p in rates):
        raise ValueError("Use equally long vectors of persistent rates in [0,1].")
    return all(prod((1-2*p)**c for p, c in zip(rates, row, strict=True)) == 1
               for row in matrix)


@dataclass
class System:
    left_fidelity: tuple
    right_fidelity: tuple
    left_fresh: tuple
    right_fresh: tuple
    permutation: tuple
    matrix: tuple

    def accepts(self, p, q):
        """Check full rational rate vectors against this prescribed mask pair."""
        def retained(rates, fresh):
            pairs = tuple(zip(map(Q, rates), fresh, strict=True))
            if any((r == Q(1, 2)) != bool(b) for r, b in pairs):
                return None
            return tuple(r for r, b in pairs if not b)

        u, v = retained(p, self.left_fresh), retained(q, self.right_fresh)
        return u is not None and v is not None and satisfied(self.matrix, u, v)


def at_candidate(left, right, k, x, r, y, s):
    """Enumerate the rate systems at fidelities x**r and y**s."""
    F = conditional_polynomials(left, k, r)
    G = conditional_polynomials(right, k, s)
    for u in bits(len(next(iter(F)))):
        a = masked(F, u)
        for v in bits(len(next(iter(G)))):
            if len(u)-sum(u) != len(v)-sum(v):
                continue
            perm = row_matching(x, a, y, masked(G, v))
            if perm is not None:
                yield System((x, r), (y, s), u, v, perm, walsh_matrix(perm))


def collision_systems(left, right, k):
    """Yield all systems. Each output includes a collision with the other bits frozen."""
    if k < 2 or unpack(left)[2] != unpack(right)[2] or canonical(left) == canonical(right):
        raise ValueError("Use distinct networks on the same leaves and k >= 2.")
    F, G = (profile(assignment_data(g)[2]) for g in (left, right))
    for candidate in matches(F, G):
        yield from at_candidate(left, right, k, *candidate)
