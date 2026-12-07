"""Exact small-input history distributions for a port-decorated network."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, prod

Edge = tuple[str, str]
Port = tuple[str, str, str]
Configuration = tuple[int, ...]
Mark = tuple[str, str, str, int]
History = tuple[Mark, ...]
Polynomial = dict[History, Fraction]


@dataclass
class Factor:
    ports: tuple[Port, ...]
    table: dict[tuple[Configuration, ...], Polynomial]


def configurations(size):
    """All partitions of subsets, using disjoint bit masks for lineage blocks."""
    states = [()]
    for label in range(size):
        bit = 1 << label
        expanded = list(states)
        for state in states:
            expanded.append(tuple(sorted((*state, bit))))
            for index, block in enumerate(state):
                expanded.append(tuple(sorted((*state[:index], block | bit, *state[index + 1:]))))
        states = expanded
    return states


@cache
def ranked_paths(start):
    """List ranked merge paths with their visited sets, including the empty path."""
    paths = [(start, ())]
    for i, j in combinations(range(len(start)), 2):
        merged = start[i] | start[j]
        next_state = tuple(sorted((merged, *(block for index, block in enumerate(start)
                                             if index != i and index != j))))
        for finish, tail in ranked_paths(next_state):
            paths.append((finish, (merged, *tail)))
    return tuple(paths)


@cache
def path_probability(start_count, finish_count, survival):
    """Probability of one specified history of adjacent Kingman mergers.

    survival is exp(-time) in pair coalescent units, or zero for the infinite
    root population. The rate set contains both zero rates only if the path
    would go from a positive count to zero, which is outside this function.
    """
    rates = [comb(number, 2) for number in range(finish_count, start_count + 1)]
    return sum(
        (survival ** rate / prod(other - rate for other in rates if other != rate)
         for rate in rates),
        Fraction(0),
    )


def add_polynomial(destination, source):
    for marks, coefficient in source.items():
        destination[marks] = destination.get(marks, 0) + coefficient


def multiply_add(destination, first, second):
    for a, mass_a in first.items():
        for b, mass_b in second.items():
            combined = tuple(sorted((*a, *b)))
            destination[combined] = destination.get(combined, 0) + mass_a * mass_b


def multiply(first, second):
    common = tuple(p for p in first.ports if p in second.ports)
    first_keys = [first.ports.index(p) for p in common]
    second_keys = [second.ports.index(p) for p in common]
    appended = [i for i, p in enumerate(second.ports) if p not in common]
    lookup = defaultdict(list)
    for x, polynomial in second.table.items():
        key = tuple(x[i] for i in second_keys)
        lookup[key].append((x, polynomial))
    table = {}
    for x, first_poly in first.table.items():
        key = tuple(x[i] for i in first_keys)
        for y, second_poly in lookup[key]:
            row = x + tuple(y[i] for i in appended)
            multiply_add(table.setdefault(row, {}), first_poly, second_poly)
    return Factor(first.ports + tuple(second.ports[i] for i in appended), table)


def discard(factor, port):
    position = factor.ports.index(port)
    table = {}
    for row, polynomial in factor.table.items():
        retained = row[:position] + row[position + 1:]
        add_polynomial(table.setdefault(retained, {}), polynomial)
    return Factor(factor.ports[:position] + factor.ports[position + 1:], table)


def contract(factors, keep=()):
    """Sparse finite contraction, keeping the specified boundary configurations."""
    factors = list(factors)
    active = set().union(*(factor.ports for factor in factors)) - set(keep)
    while active:
        def bucket_cost(port):
            incident_ports = set().union(*(factor.ports for factor in factors
                                           if port in factor.ports))
            return len(incident_ports), port

        port = min(active, key=bucket_cost)
        bucket = [factor for factor in factors if port in factor.ports]
        joint = bucket[0]
        for factor in bucket[1:]:
            joint = multiply(joint, factor)
        factors = [factor for factor in factors if port not in factor.ports]
        factors.append(discard(joint, port))
        active.remove(port)

    result = Factor((), {(): {(): Fraction(1)}})
    for factor in factors:
        result = multiply(result, factor)
    return result


def port(side, edge):
    return (side, *edge)


def population_factor(edge, survival, states, *, mark_routes=False):
    table = {}
    for initial in states:
        for final, path in ranked_paths(initial):
            mass = path_probability(len(initial), len(final), survival)
            if not mass:
                continue
            marks = [("coal", *edge, merged) for merged in path]
            if mark_routes:
                marks.extend(("route", *edge, block) for block in initial)
            history = tuple(sorted(marks))
            polynomial = table.setdefault((initial, final), {})
            polynomial[history] = polynomial.get(history, 0) + mass
    return Factor((port("enter", edge), port("exit", edge)), table)


def root_factor(root, edge, states, label_mask):
    table = {}
    for initial in states:
        if sum(initial) != label_mask:
            continue
        mass = path_probability(len(initial), 1, Fraction(0))
        polynomial = {}
        for final, path in ranked_paths(initial):
            if final == (label_mask,):
                history = tuple(sorted(("coal", "", root, merged) for merged in path))
                polynomial[history] = polynomial.get(history, 0) + mass
        table[initial,] = polynomial
    return Factor((port("exit", edge),), table)


def reticulation_factor(parents, child, chance, states):
    table = {}
    incoming = (port("exit", child),)
    for initial in states:
        for size in range(len(initial) + 1):
            mass = chance ** size * (1 - chance) ** (len(initial) - size)
            if not mass:
                continue
            for group in combinations(initial, size):
                other = tuple(block for block in initial if block not in group)
                table[(initial, group, other)] = {(): mass}
    return Factor(incoming + tuple(port("enter", e) for e in parents), table)


def tree_factor(parent, children, states, leaf_config):
    if not children:
        return Factor((port("enter", parent),), {(leaf_config,): {(): Fraction(1)}})
    by_union = {state: sum(state) for state in states}
    table = {
        (left, right, tuple(sorted((*left, *right)))): {(): Fraction(1)}
        for left in states for right in states if not by_union[left] & by_union[right]
    }
    return Factor(tuple(port("exit", e) for e in children) + (port("enter", parent),),
                  table)


def history_law(edges, samples, gamma, *, mark_routes=False, by_component=True):
    """Return exact history coefficients for a binary rooted network with stem.

    edges maps every arc (parent, child) to its pair survival exp(-time).
    Vertex names are nonempty strings.
    samples maps each sampled species leaf to a list of distinct label indices
    forming 0..m-1 over all leaves. gamma gives both parent probabilities at
    each reticulation, keyed by arc. Coal events above the root use ("", root).
    """
    node_names = {v for e in edges for v in e}
    if any(not isinstance(v, str) or not v for v in node_names):
        raise ValueError("vertex names must be nonempty strings")
    parents = {v: [] for v in node_names}
    children = {v: [] for v in node_names}
    for src, dst in edges:
        parents[dst].append((src, dst))
        children[src].append((src, dst))
    roots = [v for v in node_names if not parents[v]]
    if len(roots) != 1:
        raise ValueError("the network must have exactly one root")
    root = roots[0]
    allowed_degrees = {(1, 0), (1, 2), (2, 1)}
    if len(children[root]) != 1 or any(
            (len(parents[v]), len(children[v])) not in allowed_degrees
            for v in node_names if v != root):
        raise ValueError("expected a binary phylogenetic network with a root stem")

    pending_parents = {v: len(parents[v]) for v in node_names}
    order = [root]
    component = {}
    for v in order:
        if v == root or len(parents[v]) == 2:
            component[v] = v
        else:
            component[v] = component[parents[v][0][0]]
        for _, child in children[v]:
            pending_parents[child] -= 1
            if pending_parents[child] == 0:
                order.append(child)
    if len(order) != len(node_names):
        raise ValueError("the network must be acyclic")
    cuts = {e for e in edges if len(parents[e[1]]) == 2}
    size = sum(len(labels) for labels in samples.values())
    if size < 1:
        raise ValueError("at least one sample is required")
    labels = sorted(label for members in samples.values() for label in members)
    if labels != list(range(size)) or any(v not in children or children[v] for v in samples):
        raise ValueError("sample labels must be 0..m-1 and occur at network leaves")
    if any(not 0 <= Fraction(x) <= 1 for x in edges.values()):
        raise ValueError("expected pair survival in [0, 1]")
    states = configurations(size)

    grouped = defaultdict(list)
    boundary = defaultdict(set)
    for edge, survival in edges.items():
        src, dst = edge
        grouped[component[src]].append(population_factor(
            edge, Fraction(survival), states, mark_routes=mark_routes and edge in cuts
        ))
        if edge in cuts:
            cut = port("enter", edge)
            boundary[component[src]].add(cut)
            boundary[component[dst]].add(cut)
    for v in sorted(node_names):
        down = children[v]
        up = parents[v]
        if v == root:
            child, = down
            factor = root_factor(root, child, states, (1 << size) - 1)
        elif len(up) == 2:
            child, = down
            chance, other = (Fraction(gamma[e]) for e in up)
            if not 0 <= chance <= 1 or chance + other != 1:
                raise ValueError("reticulate parent probabilities must sum to one")
            factor = reticulation_factor(up, child, chance, states)
        else:
            parent, = up
            leaf_config = tuple(sorted(1 << label for label in samples.get(v, ())))
            factor = tree_factor(parent, down, states, leaf_config)
        grouped[component[v]].append(factor)
    if by_component:
        factors = [contract(group, boundary[key]) for key, group in grouped.items()]
    else:
        factors = [factor for group in grouped.values() for factor in group]
    return contract(factors).table.get((), {})
