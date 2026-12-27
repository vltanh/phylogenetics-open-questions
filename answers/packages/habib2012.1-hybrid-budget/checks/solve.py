"""Solve a small dense triplet profile under a level cap and emit a witness."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path

from witnesses import (
    Network, lift, optimal_modules, reduction, tree_network, triplet, universal,
)


def networks(taxa, rank):
    """Enumerate binary DAGs in topological order, with labelled leaves last."""
    labels = sorted(taxa)
    n = len(labels)
    if n == 1:
        if rank == 0:
            yield tree_network(labels[0])
        return
    internal = n + 2 * rank - 1
    total = internal + n
    tagged = {internal + index: label for index, label in enumerate(labels)}
    for hybrids in combinations(range(1, internal), rank):
        joins = set(hybrids)
        free = [1 if v in joins else 2 for v in range(internal)]
        edges = set()

        def visit(v):
            if v == total:
                if not any(free):
                    yield Network(set(edges), dict(tagged), total)
                return
            possible = [p for p in range(min(v, internal)) if free[p]]
            for parents in combinations(possible, 2 if v in joins else 1):
                for p in parents:
                    edges.add((p, v))
                    free[p] -= 1
                yield from visit(v + 1)
                for p in parents:
                    edges.remove((p, v))
                    free[p] += 1

        yield from visit(1)


def validate(data):
    cap = data["cap"]
    if type(cap) is not int or cap < 0:
        raise ValueError("Use a nonnegative integer cap")
    if "macro" in data:
        leaves = set()

        def parse(node):
            if type(node) is int and node >= 0 and node not in leaves:
                leaves.add(node)
                return node
            if not isinstance(node, list) or len(node) != 2:
                raise ValueError("Use a binary macro tree with distinct nonnegative integer leaves")
            return tuple(parse(child) for child in node)

        if "triplets" in data or "taxa" in data:
            raise ValueError("Supply either a macro tree or a triplet profile")
        return cap, parse(data["macro"]), None
    labels = data["taxa"]
    if not labels or any(type(x) is not int or x < 0 for x in labels):
        raise ValueError("Use a nonempty list of nonnegative integer labels")
    taxa = set(labels)
    if len(taxa) != len(labels):
        raise ValueError("Taxon labels must be distinct")
    table = set()
    for row in data["triplets"]:
        if (not isinstance(row, list) or len(row) != 3 or
                any(type(x) is not int or x not in taxa for x in row) or len(set(row)) != 3):
            raise ValueError("Each triplet needs distinct listed labels")
        table.add(triplet(*row))
    if len({frozenset(t) for t in table}) != sum(1 for _ in combinations(taxa, 3)):
        raise ValueError("The triplet table must be dense")
    return cap, None, (taxa, table)


def exact(table, taxa, cap):
    """Apply the verified budget bound to the residual profile."""
    small, kept, lifts = reduction(table, taxa)
    n = len(kept)
    if n >= 3 and len(small) == n * (n - 1) * (n - 2) // 2:
        return lift(universal(kept), lifts) if cap >= n - 1 else None
    limit = min(n - 1, cap * ((n - 1) // 2))
    for rank in range(limit + 1):
        for candidate in networks(kept, rank):
            if candidate.level() <= cap and small <= candidate.displays():
                return lift(candidate, lifts)
    return None


def solve(data):
    cap, macro, profile = validate(data)
    if macro is None:
        net = exact(profile[1], profile[0], cap)
    else:
        net = optimal_modules(macro, cap) if cap >= 2 else None
    if net is None:
        return {"status": "infeasible"}
    root = net.check()
    level = net.level()
    if level > cap:
        raise RuntimeError("Candidate exceeds its level cap")
    return {
        "status": "optimal",
        "hybrids": net.hybrid_count(),
        "level": level,
        "root": root,
        "arcs": sorted(net.arcs),
        "labels": sorted(net.labels.items()),
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path, help="JSON file containing a cap and a dense profile or macro tree")
    args = parser.parse_args()
    try:
        print(json.dumps(solve(json.loads(args.profile.read_text()))))
    except (ValueError, KeyError, TypeError) as e:
        parser.error(str(e))
