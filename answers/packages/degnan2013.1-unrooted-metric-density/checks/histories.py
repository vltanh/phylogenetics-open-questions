"""Evaluate a finite list of dated network histories on a metric gene tree.

Each history fixes a rooted gene topology, population intervals, branching
choices and the order of events. Its caller supplies the resulting edge
constants, event rates, prior probability, legality and integrated hazard.
A child clade indexes the edge from its parent. Times and lengths use
fractions. The log density is a floating-point convenience.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import exp, log, prod
from typing import Callable

from density import gene_nodes, rooted_from_metric, shape_messages, leaves


@dataclass(frozen=True)
class History:
    tree: tuple
    constant: dict
    mutation: dict
    pair_rate: dict
    weight: Q
    legal: Callable
    hazard: Callable


def contribution(graph, cell):
    """Return the exact factors on a legal interior or None off its image."""
    order, children, parent, root = gene_nodes(cell.tree)
    if not 0 < cell.weight <= 1 or not order:
        raise ValueError("A positive history probability and a nontrivial tree are required")
    if set(cell.constant) != set(parent):
        raise ValueError("Each gene edge needs its affine constant")
    if any(cell.mutation[v] <= 0 or cell.pair_rate[v] <= 0 for v in order):
        raise ValueError("Positive event rates are required")
    tips = {next(iter(u)) for u, vs in graph.items() if len(vs) == 1}
    if tips != root:
        raise ValueError("The observed and candidate sample labels must agree")
    offset = {root: Q(0)}
    for p in reversed(order):
        for v in children[p]:
            offset[v] = offset[p] - cell.constant[v]
    base = min(offset[frozenset([i])] for i in root)
    pendant = {i: offset[frozenset([i])] - base for i in root}
    try:
        decoded, z, _ = rooted_from_metric(graph, pendant)
    except ValueError:
        return None
    if set(z) != set(order) or leaves(decoded) != root:
        return None
    times = {v: (z[v] + base - offset[v]) / cell.mutation[v] for v in order}
    if any(times[p] <= times.get(v, 0) for v, p in parent.items()):
        return None
    if not cell.legal(times):
        return None
    hazard = cell.hazard(times)
    if hazard < 0:
        raise ValueError("Negative integrated hazard")
    jac2 = (4 * shape_messages(cell.tree[0])[0] * shape_messages(cell.tree[1])[0]
            * prod(cell.mutation[v] for v in order)**2)
    factor = cell.weight * prod(cell.pair_rate[v] for v in order)
    return dict(times=times, prefactor=factor, hazard=hazard, jacobian_squared=jac2)


def log_fraction(x):
    x = Q(x)
    return log(x.numerator) - log(x.denominator)


def evaluate(graph, histories):
    """Sum the densities over distinct latent histories, including overlaps."""
    terms = [t for cell in histories if (t := contribution(graph, cell)) is not None]
    logs = [log_fraction(t["prefactor"]) - float(t["hazard"])
            - log_fraction(t["jacobian_squared"]) / 2 for t in terms]
    peak = max(logs, default=float("-inf"))
    value = peak if peak == float("-inf") else peak + log(sum(exp(x - peak) for x in logs))
    return terms, value
