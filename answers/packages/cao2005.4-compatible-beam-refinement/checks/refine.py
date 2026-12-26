#!/usr/bin/env python3
"""Exact fixed-pool beam selection with compressed residue coordinates."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Beam:
    width: int
    starts: tuple[tuple[int, int], ...]

    @property
    def area(self):
        return self.width * len(self.starts)


def row_orders(lengths, beams):
    """Index candidate intervals by row and validate the disjoint-pool promise."""
    rows = [[] for _ in lengths]
    for b, beam in enumerate(beams):
        if beam.width <= 0 or len(beam.starts) < 2:
            raise ValueError("a beam needs positive width and at least two rows")
        seen = set()
        for row, start in beam.starts:
            if (row in seen or not 0 <= row < len(rows) or
                    not 0 <= start <= lengths[row] - beam.width):
                raise ValueError("invalid beam occurrence")
            seen.add(row)
            rows[row].append((start, b))
    for row in rows:
        row.sort()
        for (start, b), (next_start, _) in zip(row, row[1:]):
            if start + beams[b].width > next_start:
                raise ValueError("two candidates use the same residue")
    return [[b for _, b in row] for row in rows]


def adjacent_arcs(n, orders):
    out = [set() for _ in range(n)]
    rev = [set() for _ in range(n)]
    for row in orders:
        for x, y in zip(row, row[1:]):
            out[x].add(y)
            rev[y].add(x)
    return out, rev


def partition(out, rev):
    """Compute SCCs and the local bit index of each vertex."""
    finish = []
    seen = set()
    for start, neighbors in enumerate(out):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(neighbors))]
        while stack:
            v, neighbors = stack[-1]
            w = next(neighbors, None)
            if w is None:
                stack.pop()
                finish.append(v)
            elif w not in seen:
                seen.add(w)
                stack.append((w, iter(out[w])))
    groups = []
    group_id = [-1] * len(out)
    local_bit = [0] * len(out)
    for start in reversed(finish):
        if group_id[start] >= 0:
            continue
        group = [start]
        group_id[start] = len(groups)
        local_bit[start] = 1
        for v in group:
            for w in rev[v]:
                if group_id[w] < 0:
                    group_id[w] = len(groups)
                    local_bit[w] = 1 << len(group)
                    group.append(w)
        groups.append(group)
    return groups, group_id, local_bit


def largest_acyclic_subset(out_masks, values):
    """Sink deletion over subsets. Scores and arcs are local to one SCC."""
    count = 1 << len(out_masks)
    acyclic = bytearray(count)
    acyclic[0] = 1
    weight = [0] * count
    best = 0
    for mask in range(1, count):
        first = mask & -mask
        weight[mask] = weight[mask ^ first] + values[first.bit_length()-1]
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            if out_masks[bit.bit_length()-1] & mask == 0:
                acyclic[mask] = acyclic[mask ^ bit]
                break
        if acyclic[mask] and weight[mask] > weight[best]:
            best = mask
    return best


def optimize_area_disjoint(lengths, beams):
    orders = row_orders(lengths, beams)
    out, rev = adjacent_arcs(len(beams), orders)
    groups, component, local_bit = partition(out, rev)
    local_out = [0] * len(beams)
    for row in orders:
        suffix_masks = {}
        for b in reversed(row):
            group = component[b]
            after = suffix_masks.get(group, 0)
            local_out[b] |= after
            suffix_masks[group] = after | local_bit[b]
    chosen = set()
    for group in groups:
        mask = largest_acyclic_subset([local_out[b] for b in group],
                                      [beams[b].area for b in group])
        chosen.update(b for b in group if local_bit[b] & mask)
    return frozenset(chosen)


def realize_disjoint(lengths, beams, chosen):
    """Yield residue-index column sets for the chosen beams."""
    orders = row_orders(lengths, beams)
    out, rev = adjacent_arcs(len(beams), [[b for b in row if b in chosen] for row in orders])
    indegree = [len(row) for row in rev]
    order = [b for b in range(len(beams)) if b in chosen and not indegree[b]]
    for b in order:
        for nxt in out[b]:
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                order.append(nxt)
    if len(order) != len(chosen):
        raise ValueError("chosen beams are cyclic")
    next_pos = [0] * len(lengths)
    for b in order:
        beam = beams[b]
        for row, start in beam.starts:
            for i in range(next_pos[row], start):
                yield frozenset({(row, i)})
            next_pos[row] = start + beam.width
        for offset in range(beam.width):
            yield frozenset((row, start + offset) for row, start in beam.starts)
    for row, length in enumerate(lengths):
        for pos in range(next_pos[row], length):
            yield frozenset({(row, pos)})


def full_height_graph(lengths, beams):
    """Topologically ordered vertices and arcs weighted by region width."""
    k = len(lengths)
    if k < 2 or not sum(lengths):
        raise ValueError("need two or more rows and a nonempty alignment")
    starts = []
    for beam in beams:
        entries = dict(beam.starts)
        if len(beam.starts) != k or set(entries) != set(range(k)) or beam.width < 1:
            raise ValueError("expected a positive full-height beam")
        positions = tuple(entries[i] for i in range(k))
        if any(not 0 <= p <= n-beam.width for p, n in zip(positions, lengths)):
            raise ValueError("invalid beam occurrence")
        starts.append(positions)

    order = sorted(range(len(beams)), key=lambda b: starts[b][0])
    m = len(beams)
    start_node, end_node = m, m+1
    incoming = [[] for _ in range(m+2)]
    for j, b in enumerate(order):
        width = beams[b].width
        incoming[b].append((start_node, width, max(starts[b]) + width))
        for i in range(j):
            a = order[i]
            gaps = [y - x - beams[a].width for x, y in zip(starts[a], starts[b])]
            if min(gaps) >= 0:
                incoming[b].append((a, width, max(gaps) + width))
        tail = max(n - p - width for n, p in zip(lengths, starts[b]))
        incoming[end_node].append((b, 0, tail))
    incoming[end_node].append((start_node, 0, max(lengths)))
    return order + [end_node], incoming


def best_chain(graph, num, den):
    """Maximize den * (credited beam width) - num * (alignment length)."""
    order, incoming = graph
    end = len(incoming)-1
    start = end-1
    records = [(0, 0, None)] * len(incoming)
    for b in order:
        best_value = None
        for a, gain, extra in incoming[b]:
            prev_weight, prev_length, _ = records[a]
            weight, length = prev_weight + gain, prev_length + extra
            value = den * weight - num * length
            if best_value is None or value > best_value:
                best_value = value
                records[b] = (weight, length, a)
    weight, length, b = records[end]
    chosen = []
    while b != start:
        chosen.append(b)
        b = records[b][2]
    return tuple(reversed(chosen)), weight, length


def optimize_full_height(lengths, beams, objective):
    graph = full_height_graph(lengths, beams)
    if objective == "area":
        return best_chain(graph, 0, 1)
    if objective != "bar":
        raise ValueError("objective must be area or bar")
    n = sum(lengths)
    lower, upper = Fraction(0), Fraction(1)
    witness = best_chain(graph, 0, 1)
    while upper - lower >= Fraction(1, n*n):
        value = (lower + upper) / 2
        chosen, width, length = best_chain(graph, value.numerator, value.denominator)
        if width * value.denominator >= length * value.numerator:
            lower = value
            witness = chosen, width, length
        else:
            upper = value
    return witness
