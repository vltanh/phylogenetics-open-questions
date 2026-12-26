"""Exact minimum-cost diploid perfect-phylogeny completion."""
from __future__ import annotations

import argparse
import json
from itertools import combinations
from pathlib import Path

from pysat.examples.rc2 import RC2
from pysat.formula import IDPool, WCNF


STATES = ((0, 0), (0, 1), (1, 0), (1, 1))


def genotype(first, second):
    """Use Eskin et al.'s codes: 0 and 1 homozygous, 2 heterozygous."""
    return first if first == second else 2


def parse_cost(cell):
    if cell is None:
        return (0, 0, 0)
    if type(cell) is int and cell in (0, 1, 2):
        return tuple(int(state != cell) for state in range(3))
    if isinstance(cell, (list, tuple)) and len(cell) == 3:
        if all(cost is None or (type(cost) is int and cost >= 0) for cost in cell):
            return tuple(cell)
    raise ValueError("a cell must be 0, 1, 2, null, or three nonnegative costs")


def literal(variable, value):
    return variable if value else -variable


def build_tree(haplotypes, root):
    """Represent equal mutation supports by a deterministic chain of site edges."""
    flat = [haplotype for pair in haplotypes for haplotype in pair]
    supports = [
        frozenset(index for index, haplotype in enumerate(flat) if haplotype[site] != bit)
        for site, bit in enumerate(root)
    ]
    sites = sorted(
        (site for site, support in enumerate(supports) if support),
        key=lambda site: (-len(supports[site]), site),
    )
    edges = []
    vertices = [tuple(root)]
    reached = [0] * len(flat)
    for site in sites:
        support = supports[site]
        # All supporting samples share the same deepest previously inserted ancestor.
        parent = reached[next(iter(support))]
        if any(reached[sample] != parent for sample in support):
            raise RuntimeError("nonlaminar mutation supports")
        child = len(vertices)
        new_label = list(vertices[parent])
        new_label[site] ^= 1
        vertices.append(tuple(new_label))
        edges.append((parent, child, site))
        for sample in support:
            reached[sample] = child
    if any(vertices[vertex] != haplotype for vertex, haplotype in zip(reached, flat)):
        raise RuntimeError("tree labels disagree with the haplotype witness")
    return {
        "root": root,
        "edges": edges,
        "vertices": vertices,
        "samples": [tuple(reached[i : i + 2]) for i in range(0, len(reached), 2)],
    }


def score_tree(data, parents, root):
    """Minimum cost on a supplied event tree, whose site j enters vertex j + 1."""
    root = tuple(root)
    width = len(root)
    if len(parents) != width or any(type(bit) is not int or bit not in (0, 1) for bit in root):
        raise ValueError("one valid parent and root bit per site are required")
    children = [[] for _ in range(width + 1)]
    for child, parent in enumerate(parents, 1):
        if type(parent) is not int or not 0 <= parent <= width or child == parent:
            raise ValueError("invalid parent")
        children[parent].append(child)
    order = [0]
    for node in order:
        order.extend(children[node])
    if len(order) != width + 1:
        raise ValueError("the parent array must form one rooted tree")

    total = 0
    for row in data:
        if len(row) != width:
            raise ValueError("rows and the root must have the same width")
        costs = tuple(map(parse_cost, row))
        subtree = [None] * (width + 1)
        for node in reversed(order):
            # Unallocated copies may both be placed at this node at no cost.
            best = (0, 0, 0)
            for child in children[node]:
                site = child - 1
                edge_cost = tuple(costs[site][state] for state in (root[site], 2, 1 - root[site]))
                merged = []
                for count in range(3):
                    options = []
                    for sent in range(count + 1):
                        parts = (best[count - sent], subtree[child][sent], edge_cost[sent])
                        if None not in parts:
                            options.append(sum(parts))
                    merged.append(min(options, default=None))
                best = merged
            subtree[node] = best
        row_cost = subtree[0][2]
        if row_cost is None:
            return None
        total += row_cost
    return total


def solve(data, root=None, *, eager=False):
    if root is not None:
        root = tuple(root)
        if any(type(bit) is not int or bit not in (0, 1) for bit in root):
            raise ValueError("the root must be a binary vector")
    rows = [tuple(map(parse_cost, row)) for row in data]
    width = len(rows[0]) if rows else (len(root) if root is not None else 0)
    if any(len(row) != width for row in rows) or (root is not None and len(root) != width):
        raise ValueError("rows and the root must have the same width")

    formula = WCNF()
    pool = IDPool()
    phase = [[pool.id((copy, site)) for site in range(width)] for copy in range(2 * len(rows))]
    for row, costs in enumerate(rows):
        for site, cell_costs in enumerate(costs):
            calls = [pool.id(("call", row, site, state)) for state in range(3)]
            formula.append(calls)
            for first, second in combinations(calls, 2):
                formula.append([-first, -second])
            for first, second in STATES:
                formula.append(
                    [
                        -literal(phase[2 * row][site], first),
                        -literal(phase[2 * row + 1][site], second),
                        calls[genotype(first, second)],
                    ]
                )
            for call, cost in zip(calls, cell_costs):
                if cost is None:
                    formula.append([-call])
                elif cost:
                    formula.append([-call], weight=cost)

    site_pairs = tuple(combinations(range(width), 2))
    inserted = set()

    def patterns(left, right):
        anchor = (root[left], root[right]) if root is not None else None
        return tuple(pair for pair in STATES if pair != anchor)

    def enforce(left, right):
        forbidden = patterns(left, right)
        witnesses = [pool.id(("absent", left, right, pair)) for pair in forbidden]
        formula.append(witnesses)
        for witness, (first, second) in zip(witnesses, forbidden):
            for haplotype in phase:
                formula.append(
                    [-witness, -literal(haplotype[left], first), -literal(haplotype[right], second)]
                )
        inserted.add((left, right))

    if eager:
        for left, right in site_pairs:
            enforce(left, right)

    rounds = 0
    while True:
        rounds += 1
        with RC2(formula) as solver:
            model = solver.compute()
            cost = solver.cost
        if model is None:
            return None
        selected = set(model)
        flat = [tuple(int(bit in selected) for bit in haplotype) for haplotype in phase]
        conflicts = []
        for left, right in site_pairs:
            if (left, right) in inserted:
                continue
            seen = {(haplotype[left], haplotype[right]) for haplotype in flat}
            if all(pair in seen for pair in patterns(left, right)):
                conflicts.append((left, right))
        if not conflicts:
            break
        for left, right in conflicts:
            enforce(left, right)

    pairs = [tuple(flat[index : index + 2]) for index in range(0, len(flat), 2)]
    corrected = [tuple(genotype(a, b) for a, b in zip(first, second)) for first, second in pairs]
    check_cost = 0
    for costs, inferred in zip(rows, corrected):
        for cell, call in zip(costs, inferred):
            charge = cell[call]
            if charge is None:
                raise RuntimeError("solver witness uses a disallowed call")
            check_cost += charge
    if check_cost != cost:
        raise RuntimeError("solver objective disagrees with the recomputed cost")
    witness_root = root if root is not None else (flat[0] if flat else (0,) * width)
    return {
        "cost": cost,
        "corrected": corrected,
        "haplotypes": pairs,
        "tree": build_tree(pairs, witness_root),
        "relaxations_solved": rounds,
        "site_pair_blocks": len(inserted),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, help="JSON with genotypes and optional root")
    parser.add_argument("--eager", action="store_true", help="encode every site pair before solving")
    args = parser.parse_args()
    instance = json.loads(args.instance.read_text())
    solution = solve(instance["genotypes"], instance.get("root"), eager=args.eager)
    print(json.dumps(solution, indent=2))


if __name__ == "__main__":
    main()
