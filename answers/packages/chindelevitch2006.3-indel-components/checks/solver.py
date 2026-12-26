"""Exact indel-parsimony solver parameterized by live opening flags."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


def rooted_structure(edges):
    n = len(edges) + 1
    children = [[] for _ in range(n)]
    undirected = [[] for _ in range(n)]
    parents = set()
    for index, edge in enumerate(edges):
        if len(edge) != 2 or any(type(v) is not int or not 0 <= v < n for v in edge):
            raise ValueError("edge endpoints must be vertex indices")
        parent, child = edge
        if parent == child or child in parents:
            raise ValueError("each edge joins distinct vertices and each child has one parent")
        children[parent].append((child, index))
        undirected[parent].append(child)
        undirected[child].append(parent)
        parents.add(child)
    roots = set(range(n)) - parents
    if len(roots) != 1:
        raise ValueError("the tree must have one root")
    order = list(roots)
    for u in order:
        order.extend(child for child, _ in children[u])
    if len(order) != n:
        raise ValueError("every vertex must be reachable from the root")
    leaves = tuple(u for u in range(n) if not children[u])
    return children, undirected, order, leaves


def column_constraints(column, edges, structure):
    _, undirected, order, leaves = structure
    present = {leaf for leaf, value in zip(leaves, column) if value}
    n = len(order)
    if not present:
        return ((0,),) * n, ((0,),) * len(edges)
    active = set(range(n))
    degree = [len(ns) for ns in undirected]
    fringe = deque(u for u in order if degree[u] <= 1 and u not in present)
    while fringe:
        u = fringe.popleft()
        if u not in active:
            continue
        active.remove(u)
        for v in undirected[u]:
            if v in active:
                degree[v] -= 1
                if degree[v] == 1 and v not in present:
                    fringe.append(v)
    distance = {u: 0 for u in active}
    queue = deque(active)
    while queue:
        u = queue.popleft()
        for v in undirected[u]:
            if v not in distance:
                distance[v] = distance[u] + 1
                queue.append(v)
    observed = dict(zip(leaves, column))
    choices = tuple(
        (observed[u],) if u in observed else (1,) if u in active else (0, 1)
        for u in range(n)
    )
    allowed_pairs = []
    for u, v in edges:
        types = []
        for a, b in product(choices[u], choices[v]):
            if a > b and distance[u] > distance[v]:
                continue
            if a < b and distance[u] < distance[v]:
                continue
            types.append(2 * a + b)
        allowed_pairs.append(tuple(types))
    return choices, tuple(allowed_pairs)


def flags_after(flags, code):
    if code == 3:
        return 0, 0
    if code == 1:
        return 1, flags[1]
    if code == 2:
        return flags[0], 1
    return flags


def possible_flags(column_types, edge_count):
    def scan(types):
        initial = (((0,), (0,)),) * edge_count
        values = [initial]
        for edges in types:
            following = []
            for possible_types, bits in zip(edges, values[-1]):
                edge_values = set(
                    flags_after(pair, code) for pair in product(*bits) for code in possible_types
                )
                following.append(tuple(tuple(sorted({f[d] for f in edge_values})) for d in (0, 1)))
            values.append(tuple(following))
        return values

    return scan(column_types), scan(reversed(column_types))[::-1]


def cut_metadata(column_types, costs):
    before, after = possible_flags(column_types, len(costs))
    live, credits = [], []
    for lvalues, rvalues in zip(before, after):
        current_live, current_credit = [], []
        for e, weights in enumerate(costs):
            for d in (0, 1):
                if not weights[d]:
                    continue
                if len(lvalues[e][d]) == len(rvalues[e][d]) == 2:
                    current_live.append((e, d))
                if rvalues[e][d] == (1,):
                    current_credit.append((e, d))
        live.append(tuple(current_live))
        credits.append(tuple(current_credit))
    return live, credits


@dataclass
class Entry:
    raw: int | Fraction
    value: int | Fraction
    flags: tuple
    previous: object
    labels: object


def minimize_column(choices, edge_scores, structure):
    children, _, order, _ = structure
    values = [{} for _ in order]
    traceback = {}
    for u in reversed(order):
        for a in choices[u]:
            total = 0
            for v, e in children[u]:
                options = [
                    (edge_scores[e][2 * a + b] + cost, b)
                    for b, cost in values[v].items() if 2 * a + b in edge_scores[e]
                ]
                if not options:
                    break
                cost, b = min(options)
                total += cost
                traceback[u, a, v] = b
            else:
                values[u][a] = total
    root = order[0]
    if not values[root]:
        return None
    score, root_bit = min((value, a) for a, value in values[root].items())
    labels = [0] * len(order)
    labels[root] = root_bit
    for u in order:
        for v, _ in children[u]:
            labels[v] = traceback[u, labels[u], v]
    return score, tuple(labels)


def advance_entry(entry, outgoing, credit, constraints, structure, edges, costs, length):
    choices, edge_types = constraints
    local = []
    for e, (types, old, weights) in enumerate(zip(edge_types, entry.flags, costs)):
        table = {}
        for kind in types:
            new = flags_after(old, kind)
            if any((e, d) in outgoing and outgoing[e, d] != new[d] for d in (0, 1)):
                continue
            charge = 0
            if kind in (1, 2):
                d = kind - 1
                charge = weights[d + 2] * length
                if not old[d]:
                    charge += weights[d]
            table[kind] = charge - sum(weights[d] * new[d] for d in (0, 1) if (e, d) in credit)
        local.append(table)
    best = minimize_column(choices, local, structure)
    if best is None:
        return None
    corrected_increment, labeling = best
    flags = tuple(flags_after(old, 2 * labeling[u] + labeling[v])
                  for old, (u, v) in zip(entry.flags, edges))
    value = entry.raw + corrected_increment
    raw = value + sum(costs[e][d] * flags[e][d] for e, d in credit)
    return Entry(raw, value, flags, entry, labeling)


def solve(columns, edges, costs, lengths=None):
    """Columns contain leaf bits in increasing leaf index order.

    For each oriented edge, costs are (insertion open, deletion open,
    insertion extend, deletion extend). Optional positive column multiplicities
    count consecutively repeated leaf patterns.
    """
    edges = tuple(map(tuple, edges))
    costs = tuple(map(tuple, costs))
    columns = tuple(map(tuple, columns))
    lengths = (1,) * len(columns) if lengths is None else tuple(lengths)
    structure = rooted_structure(edges)
    leaf_count = len(structure[-1])
    if any(len(column) != leaf_count or
           any(not isinstance(bit, int) or bit not in (0, 1) for bit in column)
           for column in columns):
        raise ValueError("every column must contain a bit for each leaf")
    if len(costs) != len(edges) or any(
        len(weights) != 4 or any(not isinstance(weight, (int, Fraction)) or weight < 0
                                 for weight in weights) for weights in costs
    ):
        raise ValueError("each edge needs nonnegative rational opening and slope costs")
    if len(lengths) != len(columns) or any(type(length) is not int or length < 1 for length in lengths):
        raise ValueError("every column must have a positive integer length")
    constraints = [column_constraints(column, edges, structure) for column in columns]
    live, credits = cut_metadata([types for _, types in constraints], costs)
    states = {(): Entry(0, 0, ((0, 0),) * len(edges), None, None)}
    for i, (data, length) in enumerate(zip(constraints, lengths)):
        next_states = {}
        credit = set(credits[i + 1])
        for entry in states.values():
            for key in product((0, 1), repeat=len(live[i + 1])):
                next_entry = advance_entry(
                    entry, dict(zip(live[i + 1], key)), credit, data, structure, edges, costs, length
                )
                if next_entry is not None and (key not in next_states or
                                               next_entry.value < next_states[key].value):
                    next_states[key] = next_entry
        states = next_states
    result = states[()]
    score = result.raw
    labeling = []
    while result.previous is not None:
        labeling.append(result.labels)
        result = result.previous
    return score, tuple(reversed(labeling)), tuple(map(len, live))
