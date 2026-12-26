"""Exact selective multiple alignment from a finite weighted ensemble."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path
from argparse import ArgumentParser
import json


def parse_panel(data):
    lengths = data["lengths"]
    if any(type(length) is not int or length < 0 for length in lengths):
        raise ValueError("sequence lengths must be nonnegative integers")
    expected = {(row, index) for row, length in enumerate(lengths)
                for index in range(length)}
    alignments = []
    for entry in data["ensemble"]:
        mass = Fraction(entry["weight"])
        if mass < 0:
            raise ValueError("ensemble weights must be nonnegative")
        alignment = []
        previous = [-1] * len(lengths)
        seen = set()
        for column in entry["columns"]:
            canonical = tuple(sorted(tuple(residue) for residue in column))
            if not canonical:
                raise ValueError("empty column")
            rows = set()
            for residue in canonical:
                if residue not in expected:
                    raise ValueError(f"invalid residue {residue}")
                row, index = residue
                if row in rows or index <= previous[row]:
                    raise ValueError(f"reused or out-of-order residue {residue}")
                rows.add(row)
                previous[row] = index
                seen.add(residue)
            alignment.append(canonical)
        if seen != expected:
            raise ValueError("every ensemble alignment must contain every residue")
        alignments.append((mass, alignment))
    if sum((mass for mass, _ in alignments), Fraction(0)) != 1:
        raise ValueError("ensemble weights must sum to one")
    return lengths, alignments


def column_probabilities(alignments):
    probabilities = defaultdict(Fraction)
    for mass, alignment in alignments:
        if mass:
            for column in alignment:
                if len(column) > 1:
                    probabilities[column] += mass
    return dict(probabilities)


def row_occurrences(columns, selected):
    rows = defaultdict(list)
    for number in selected:
        for row, index in columns[number]:
            rows[row].append((index, number))
    return rows


def order_components(columns):
    """Contract position hubs; return components restricted to candidates."""
    size = len(columns)
    outgoing = [set() for _ in columns]
    incoming = [set() for _ in columns]

    def add(source, target):
        outgoing[source].add(target)
        incoming[target].add(source)

    for occurrences in row_occurrences(columns, range(size)).values():
        last_hub = None
        last_index = None
        for index, number in sorted(occurrences):
            if index != last_index:
                hub = len(outgoing)
                outgoing.append(set())
                incoming.append(set())
                if last_hub is not None:
                    add(last_hub, hub)
                last_index, last_hub = index, hub
            add(number, last_hub)
            add(last_hub, number)

    done = set()
    finishing_order = []
    for vertex in range(len(outgoing)):
        if vertex in done:
            continue
        done.add(vertex)
        stack = [(vertex, iter(outgoing[vertex]))]
        while stack:
            current, next_edges = stack[-1]
            successor = next(next_edges, None)
            if successor is None:
                finishing_order.append(current)
                stack.pop()
            elif successor not in done:
                done.add(successor)
                stack.append((successor, iter(outgoing[successor])))

    components = []
    for vertex in reversed(finishing_order):
        if vertex not in done:
            continue
        done.remove(vertex)
        members = []
        stack = [vertex]
        while stack:
            current = stack.pop()
            if current < size:
                members.append(current)
            new = incoming[current] & done
            done.difference_update(new)
            stack.extend(new)
        if members:
            components.append(sorted(members))
    return components


def best_component(columns, gains, component):
    """Return one optimum given that all candidate gains are positive."""
    if len(component) == 1:
        return component
    predecessors = [0] * len(component)
    local = [columns[number] for number in component]
    for occurrences in row_occurrences(local, range(len(local))).values():
        for (left, source), (right, target) in combinations(sorted(occurrences), 2):
            predecessors[target] |= 1 << source
            if left == right:
                predecessors[source] |= 1 << target

    local_gains = [gains[number] for number in component]
    count = 1 << len(component)
    feasible = bytearray(count)
    feasible[0] = 1
    values = [Fraction(0)] + [None] * (count - 1)
    optimum = 0
    for mask in range(1, count):
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            node = bit.bit_length() - 1
            if not (predecessors[node] & mask) and feasible[mask ^ bit]:
                feasible[mask] = 1
                values[mask] = values[mask ^ bit] + local_gains[node]
                if values[mask] > values[optimum]:
                    optimum = mask
                break
            remaining ^= bit
    return [number for index, number in enumerate(component)
            if optimum & (1 << index)]


def topological_columns(columns, selected):
    incoming = {number: 0 for number in selected}
    outgoing = {number: set() for number in selected}
    for occurrences in row_occurrences(columns, selected).values():
        for (p, source), (q, target) in pairwise(sorted(occurrences)):
            if p == q:
                raise ValueError("selected columns use the same residue")
            if target not in outgoing[source]:
                incoming[target] += 1
                outgoing[source].add(target)
    sources = [number for number in sorted(selected, reverse=True)
               if incoming[number] == 0]
    order = []
    while sources:
        source = sources.pop()
        order.append(source)
        for target in sorted(outgoing[source], reverse=True):
            incoming[target] -= 1
            if incoming[target] == 0:
                sources.append(target)
    if len(order) != len(selected):
        raise ValueError("selected columns cannot be ordered")
    return order


def abstained_intervals(length, retained):
    least = 0
    intervals = []
    for index in sorted(retained):
        if index > least:
            intervals.append([least, index])
        least = index + 1
    if least < length:
        intervals.append([least, length])
    return intervals


def select(data):
    lengths, panel = parse_panel(data)
    penalty = Fraction(data.get("penalty", "1"))
    if penalty < 0:
        raise ValueError("false-retention penalty must be nonnegative")
    probabilities = column_probabilities(panel)
    multiplier = 1 + penalty
    columns = [column for column, mass in probabilities.items()
               if multiplier * mass > penalty]
    gains = [len(column) * (multiplier * probabilities[column] - penalty)
             for column in columns]
    components = order_components(columns)
    selected = [number for component in components
                for number in best_component(columns, gains, component)]
    order = topological_columns(columns, selected)
    retained = row_occurrences(columns, order)
    expected_active = sum(len(column) * mass for column, mass in probabilities.items())
    expected_gain = sum((gains[number] for number in selected), Fraction(0))
    return {
        "retained_rows": sorted(retained),
        "columns": [{"residues": columns[number],
                     "probability": str(probabilities[columns[number]])}
                    for number in order],
        "abstained_intervals": [
            abstained_intervals(length, (index for index, _ in retained.get(row, [])))
            for row, length in enumerate(lengths)
        ],
        "expected_loss": str(expected_active - expected_gain),
        "positive_candidates": len(columns),
        "max_component_size": max(map(len, components), default=0),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("panel", type=Path)
    args = parser.parse_args()
    print(json.dumps(select(json.loads(args.panel.read_text())), indent=2))


if __name__ == "__main__":
    main()
