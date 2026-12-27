"""Independently enumerate small tiers and check relocation and trace kernels."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import json
import sys

ROOT_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT_DIR))
from hubs import check_slots
from growth import check_rotations
from source_check import check_growth, check_tiers, random_routes
from local_walk import (ROOT, TREE, RETIC, canonical, is_acyclic, neighborhoods,
                        neighbors, staged_path)


def layer_states(n, r):
    kinds = [ROOT]
    slots = [1]
    depth = [0]
    arcs = []
    unused = set(range(n))

    def extend(trees, retics, prior):
        if not (trees or retics or unused):
            if not any(slots):
                yield tuple(kinds), tuple(arcs)
            return
        viable = [v for v, available in enumerate(slots) if available]
        options = []
        for v in viable:
            if trees:
                options.append((TREE, (v,), 2))
            options.extend(((3, label), (v,), 0) for label in unused)
        if retics:
            options.extend((RETIC, (u, v), 1)
                           for u, v in combinations_with_replacement(viable, 2)
                           if u != v or slots[u] == 2)
        for kind, parents, out_degree in options:
            level = 1 + max(depth[v] for v in parents)
            key = level, kind, parents
            if key < prior:
                continue
            u = len(kinds)
            kinds.append(kind)
            slots.append(out_degree)
            depth.append(level)
            for v in parents:
                arcs.append((v, u))
                slots[v] -= 1
            if kind[0] == 3:
                unused.remove(kind[1])
            yield from extend(trees - (kind == TREE), retics - (kind == RETIC), key)
            if kind[0] == 3:
                unused.add(kind[1])
            for v in parents:
                arcs.pop()
                slots[v] += 1
            kinds.pop()
            slots.pop()
            depth.pop()

    yield from extend(n+r-1, r, (0, ROOT, ()))


def all_states(n, r):
    return {canonical(kinds, arcs): (kinds, arcs) for kinds, arcs in layer_states(n, r)}


def master_kernels(n, r):
    states = all_states(n, r)
    edges = {key: set(neighbors(kinds, arcs)) for key, (kinds, arcs) in states.items()}
    stage_checks = 0
    for key, (kinds, arcs) in states.items():
        snapshots = list(staged_path(kinds, arcs))
        assert len(snapshots) == 2 * r + 1
        previous = key
        for candidate in snapshots[1:]:
            assert is_acyclic(kinds, candidate)
            image = canonical(kinds, candidate)
            assert previous == image or image in edges[previous]
            previous = image
            stage_checks += 1
        _, children = neighborhoods(kinds, snapshots[-1])
        stem = 0
        for _ in range(r):
            (t,) = children[stem]
            h, twin = children[t]
            assert h == twin and kinds[t] == TREE and kinds[h] == RETIC
            stem = h

    discovered = {next(iter(states))}
    queue = list(discovered)
    degree = {u: len(adjacent) for u, adjacent in edges.items()}
    kernels = {}
    for u, adjacent in edges.items():
        assert len(adjacent) <= 3 * len(states[u][1]) ** 2
        assert all(v in states and u in edges[v] for v in adjacent)
        row = {v: Fraction(1, 2 * max(degree[u], degree[v])) for v in adjacent}
        row[u] = 1 - sum(row.values())
        kernels[u] = row
        assert row[u] >= Fraction(1, 2)
    for u in queue:
        for v in edges[u]:
            if v not in discovered:
                discovered.add(v)
                queue.append(v)
    assert discovered == states.keys()
    return states, kernels, stage_checks


def exact_trace(kernels, simple):
    """Eliminate transient states by first-step substitution."""
    matrix = {u: kernels[u].copy() for u in kernels}
    for u in sorted(set(matrix) - simple):
        transitions = matrix.pop(u)
        hold = transitions.pop(u, 0)
        for row in matrix.values():
            incoming = row.pop(u, 0)
            if incoming:
                for v, mass in transitions.items():
                    row[v] = row.get(v, 0) + incoming * mass / (1 - hold)
    for u, row in matrix.items():
        assert sum(row.values()) == 1
        assert row[u] >= Fraction(1, 2)
        for v, mass in row.items():
            assert mass == matrix[v].get(u, 0)


def root_groups(n):
    groups = defaultdict(dict)
    for key, (kinds, arcs) in all_states(n, 0).items():
        _, children = neighborhoods(kinds, arcs)
        order = [0]
        for u in order:
            order.extend(children[u])
        mask = {u: (1 << kinds[u][1] if kinds[u][0] == 3 else 0) for u in order}
        for u in reversed(order):
            if children[u]:
                mask[u] = sum(mask[v] for v in children[u])
        full = mask[0]
        shape = frozenset(min(mask[v], full ^ mask[v]) for u, v in arcs if u)
        groups[shape][key] = kinds, arcs
    checked = 0
    for by_root in groups.values():
        assert len(by_root) == 2 * n - 3
        edges = {}
        for key, (kinds, arcs) in by_root.items():
            _, children = neighborhoods(kinds, arcs)
            (t,) = children[0]
            targets = set()
            for s, c in (children[t], children[t][::-1]):
                if kinds[s] != TREE:
                    continue
                for v in children[s]:
                    base = set(arcs) - {(0, t), (t, s), (t, c), (s, v)}
                    candidate = base | {(0, s), (s, t), (t, c), (t, v)}
                    image = canonical(kinds, candidate)
                    assert image in by_root and image in neighbors(kinds, arcs)
                    targets.add(image)
                    checked += 1
            edges[key] = targets
        for source in edges:
            seen = {source}
            queue = [source]
            for u in queue:
                for v in edges[u] - seen:
                    seen.add(v)
                    queue.append(v)
            assert seen == edges.keys()
    return checked


if __name__ == "__main__":
    reports = []
    tiers = defaultdict(list)
    published = {(2, 0): 1, (2, 1): 2, (2, 2): 18, (2, 3): 225,
                 (3, 0): 3, (3, 1): 21, (3, 2): 279, (4, 0): 15, (4, 1): 228}
    for (n, r), total in published.items():
        states, kernel, checked = master_kernels(n, r)
        simple = {k for k, (_, arcs) in states.items() if len(arcs) == len(set(arcs))}
        assert len(simple) == total
        assert len(tiers[n]) == r
        tiers[n].append({k: states[k] for k in sorted(simple)})
        if len(states) <= 60:
            exact_trace(kernel, simple)
        reports.append({"leaves": n, "rank": r, "states": len(states), "simple": len(simple),
                        "staging_edges_checked": checked, "rational_trace_checked": len(states) <= 60})
    print(json.dumps({"network_tiers": reports,
                      "simple_proposals": {n: check_tiers(t) for n, t in tiers.items()},
                      "tree_edits": {n: check_growth(n) for n in range(1, 7)},
                      "rotation_capacity": {n: check_rotations(n) for n in range(1, 8)},
                      "random_routes": random_routes(),
                      "slot_routes": check_slots(tiers),
                      "root_rotations_checked": sum(root_groups(n) for n in (3, 4, 5))}, indent=2))
