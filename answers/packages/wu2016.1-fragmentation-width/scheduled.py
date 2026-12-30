"""Signed product rows for coalescent likelihood on rooted binary trees."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

from algorithm import (
    GeneTree,
    Population,
    branch_transfer,
    components,
    histories,
    leaves,
    ordered_table,
    product_q,
    rate,
    sample_map,
)


def dual_grid(n):
    """Coefficients of the cardinal polynomials on 0, ..., n."""
    dual = []
    for i in range(n + 1):
        row = [Q(1)]
        for j in range(n + 1):
            if j != i:
                row = [(a - j * b) / (i - j) for a, b in zip([Q(0)] + row, row + [Q(0)])]
        dual.append(row)
    return dual


def branch_grid(n, survival):
    """Vandermonde moments for a total-dependent ordered-history coefficient."""
    basis = dual_grid(n)
    weights = ordered_table(n, survival)
    facts = [factorial(k) for k in range(n + 1)]
    for i, left in enumerate(basis):
        temp = [
            sum((left[a] * weights[a, a - d] * facts[d] for a in range(d + 1, n + 1)), Q(0))
            for d in range(n + 1)
        ]
        for j, right in enumerate(basis):
            value = sum((u * v for u, v in zip(temp, right)), Q(0))
            if value:
                yield i, j, value


def local_step(axis, i, j):
    result = defaultdict(Q)
    for a, value in axis.items():
        scale = value * i**a
        for k in range(a):
            result[a - k] += scale
            scale *= Q(j, k + 1)
    return {key: v for key, v in result.items() if v}


def expand(rows, n, survival):
    """Apply the separated branch to the incoming product rows."""
    out = []
    for i, j, weight in branch_grid(n, survival):
        if i == 0:  # Every nonempty input gets a factor zero.
            continue
        for scalar, axes in rows:
            if not axes:
                raise ValueError("A population must have a sampled descendant")
            result = tuple(local_step(axis, i, j) for axis in axes)
            if all(result):
                out.append((scalar * weight, result))
    return out


def graft_axis(tree, old):
    """Join independent component axes on the postorder skeleton."""
    if tree in old:
        return old[tree]
    if isinstance(tree, str):
        raise TypeError("A component is missing from the join")
    left, right = (graft_axis(child, old) for child in tree)
    result = defaultdict(Q)
    for a, u in left.items():
        for b, v in right.items():
            result[a + b] += comb(a + b - 2, a - 1) * u * v
    return {key: v for key, v in result.items() if v}


def combine(target, old, left, right):
    result = []
    for scalar, a in left:
        for weight, b in right:
            axes = dict(zip(old, a + b, strict=True))
            row = tuple(graft_axis(tree, axes) for tree in target)
            if all(row):
                result.append((scalar * weight, row))
    return result


def points(table):
    return [(u, tuple({a: Q(1)} for a in r)) for r, u in table.items() if u]


def pack(rows):
    table = defaultdict(Q)
    for scalar, axes in rows:
        for r in product(*axes):
            table[r] += scalar * product_q(axis[a] for a, axis in zip(r, axes))
    return {r: value for r, value in table.items() if value}


def scheduled(gene: GeneTree, species: Population, gene_species=None, cut_volume=1):
    """Use a direct table on narrow populations and product rows elsewhere.

    The root reads the single final component directly. At small boxes the
    cut consumes its product rows, applies the table branch, and returns points.
    """
    if type(cut_volume) is not int or cut_volume < 1:
        raise ValueError("A cut requires a positive integer volume")
    mapping = sample_map(gene, species, gene_species)
    stats = {
        "genes": len(mapping),
        "populations": 0,
        "active_width": 0,
        "max_state_volume": 1,
        "max_table_volume": 1,
        "max_product_rows": 0,
        "max_region_inputs": 0,
        "max_region_branches": 0,
    }

    def record(rows, inputs, branches):
        stats["max_product_rows"] = max(stats["max_product_rows"], len(rows))
        stats["max_region_inputs"] = max(stats["max_region_inputs"], inputs)
        stats["max_region_branches"] = max(stats["max_region_branches"], branches)

    def recurse(pop, root=False):
        sampled = set(pop.taxa())
        present = frozenset(g for g, s in mapping.items() if s in sampled)
        comp = components(gene, present)
        capacities = tuple(len(leaves(c)) for c in comp)
        volume = prod(capacities)
        stats["populations"] += 1
        stats["active_width"] = max(stats["active_width"], sum(a > 1 for a in capacities))
        stats["max_state_volume"] = max(stats["max_state_volume"], volume)
        if pop.children is None:
            rows = points({capacities: product_q(histories(c) for c in comp)})
            inputs, branches = 0, 0
        else:
            lc, left, li, lb = recurse(pop.children[0])
            rc, right, ri, rb = recurse(pop.children[1])
            rows = combine(comp, lc + rc, left, right)
            inputs, branches = li + ri, lb + rb
        record(rows, inputs, branches)
        if root:
            assert len(comp) == 1
            return sum(
                (
                    scalar * mass / product_q(rate(j) for j in range(2, a + 1))
                    for scalar, (axis,) in rows
                    for a, mass in axis.items()
                ),
                Q(0),
            )
        if volume <= cut_volume:
            stats["max_table_volume"] = max(stats["max_table_volume"], volume)
            rows = points(branch_transfer(pack(rows), pop.survival))
            inputs, branches = 1, 0
        else:
            rows = expand(rows, len(present), pop.survival)
            branches += 1
        record(rows, inputs, branches)
        return comp, rows, inputs, branches

    return recurse(species, True), stats
