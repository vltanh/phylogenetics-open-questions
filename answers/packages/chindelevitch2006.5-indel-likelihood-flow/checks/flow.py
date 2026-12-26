"""Compact exact trellises for the fixed tree-HMM of Diallo et al."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

C, D, I, CS, DS, IS = range(6)
ZERO = Fraction(0)
ONE = Fraction(1)


def edge_table(del_start, ins_start, extend_del, extend_ins):
    """Table 1, using source rows, destination columns and exact inputs."""
    cons = (1 - del_start) * (1 - ins_start)
    ordinary = (
        (cons, (1 - extend_del) * cons, (1 - extend_ins) * cons),
        (del_start, extend_del, (1 - extend_ins) * del_start),
        (ins_start, (1 - extend_del) * ins_start, extend_ins),
        (ONE, ZERO, ZERO),
        (ZERO, ONE, ZERO),
        (ZERO, ZERO, ONE),
    )
    return tuple(row + row for row in ordinary)


def emitted_states(parents, observed):
    """Enumerate states compatible with a partial binary leaf observation.

    Vertices are numbered root first, and parents[v-1] is the parent of v.
    The observed dictionary omits unobserved leaves. Starred branches carry
    all three allowed memories until temporal transitions restrict them.
    """
    free = [v for v in range(len(parents) + 1) if v not in observed]
    for values in product((0, 1), repeat=len(free)):
        present = dict(observed)
        present.update(zip(free, values))
        sources = present[0] + sum(
            present[v] and not present[p] for v, p in enumerate(parents, 1)
        )
        if sources != 1:
            continue
        symbols = {
            (1, 1): (C,), (1, 0): (D,), (0, 1): (I,), (0, 0): (CS, DS, IS)
        }
        yield from product(*(symbols[present[p], present[v]]
                             for v, p in enumerate(parents, 1)))


def rank_one(rows, cols, weight):
    """Return nonnegative factors for rank at most one, or None.

    The all-zero matrix factors with an identically zero left vector.
    """
    pivot = next(((a, b) for a in rows for b in cols if weight(a, b)), None)
    if pivot is None:
        return dict.fromkeys(rows, ZERO), dict.fromkeys(cols, ONE)
    a0, b0 = pivot
    left = {a: weight(a, b0) for a in rows}
    right = {b: weight(a0, b) / weight(a0, b0) for b in cols}
    if all(left[a] * right[b] == weight(a, b) for a in rows for b in cols):
        return left, right
    return None


def direct_weight(tables, past, future):
    return prod(table[a][b] for table, a, b in zip(tables, past, future))


def signatures(states, edges, keys):
    return {s: tuple(keys[e][s[e]] for e in edges) for s in states}


def make_interface(left, right, tables, use_full_rank_check=False):
    """Build a single layer of intermediate states and its two arc lists."""
    left_values = [sorted({s[e] for s in left}) for e in range(len(tables))]
    right_values = [sorted({t[e] for t in right}) for e in range(len(tables))]
    left_factor, right_factor = {}, {}
    coupled = []
    left_key, right_key = {}, {}
    for e, table in enumerate(tables):
        a, b = left_values[e], right_values[e]
        factor = rank_one(a, b, lambda u, v: table[u][v])
        if factor is not None:
            left_factor[e], right_factor[e] = factor
            continue
        coupled.append(e)
        rows, cols = {}, {}
        left_key[e] = {u: rows.setdefault(tuple(table[u][v] for v in b), u) for u in a}
        right_key[e] = {v: cols.setdefault(tuple(table[u][v] for u in a), v) for v in b}

    if use_full_rank_check:
        factors = rank_one(left, right, lambda s, t: direct_weight(tables, s, t))
        if factors is not None:
            u, v = factors
            return ([(s, ((), ()), value) for s, value in u.items() if value],
                    [(((), ()), t, value) for t, value in v.items() if value], 1)

    # Evaluate two cheap assignments of edges to either interface side.
    # A caller can make finer partitions without changing the factorization.
    options = []
    for left_edges, right_edges in ((coupled, []), ([], coupled)):
        left_sig = signatures(left, left_edges, left_key)
        right_sig = signatures(right, right_edges, right_key)
        left_set = sorted(set(left_sig.values()))
        right_set = sorted(set(right_sig.values()))
        count = len(left) * len(right_set) + len(right) * len(left_set)
        options.append((count, left_edges, right_edges, left_sig, right_sig, left_set, right_set))
    _, left_edges, right_edges, left_sig, right_sig, left_set, right_set = min(
        options, key=lambda option: option[0]
    )

    arcs_in, arcs_out = [], []
    for s in left:
        scale = prod(factor[s[e]] for e, factor in left_factor.items())
        if scale:
            for v in right_set:
                weight = scale * prod(tables[e][s[e]][b] for e, b in zip(right_edges, v))
                if weight:
                    arcs_in.append((s, (left_sig[s], v), weight))
    for t in right:
        scale = prod(factor[t[e]] for e, factor in right_factor.items())
        if scale:
            for u in left_set:
                weight = scale * prod(tables[e][a][t[e]] for e, a in zip(left_edges, u))
                if weight:
                    arcs_out.append(((u, right_sig[t]), t, weight))
    return arcs_in, arcs_out, len(left_set) * len(right_set)


def transfer(scores, arcs, maximum, pointers=None):
    result = defaultdict(Fraction)
    for source, target, weight in arcs:
        value = scores.get(source, ZERO) * weight
        if maximum:
            if value > result[target]:
                result[target] = value
                if pointers is not None:
                    pointers[target] = source
        else:
            result[target] += value
    return result


def factored_trellis(domains, tables):
    """Return arc layers and full- versus factored-graph work counts."""
    arc_layers, widths = [], []
    dense_count = 0
    for left, right in zip(domains, domains[1:]):
        dense_count += len(left) * len(right)
        before, after, width = make_interface(left, right, tables)
        if len(before) + len(after) >= len(left) * len(right) and width > 1:
            dense = [(s, t, weight) for s in left for t in right
                     if (weight := direct_weight(tables, s, t))]
            arc_layers.append(dense)
        else:
            arc_layers.extend((before, after))
        widths.append(width)
    return arc_layers, widths, dense_count


def solve(arcs, start, end, maximum):
    scores = {start: ONE}
    back = []
    for layer in arcs:
        previous = {}
        scores = transfer(scores, layer, maximum, previous)
        back.append(previous)
    answer = scores.get(end, ZERO)
    traceback = []
    if maximum and answer:
        vertex = end
        traceback.append(vertex)
        for previous in reversed(back):
            vertex = previous[vertex]
            traceback.append(vertex)
        traceback.reverse()
    return answer, traceback
