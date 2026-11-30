#!/usr/bin/env python3
"""Independent literal-graph check of the colored quartet projection lemma.

Enumerates every unrooted phylogenetic topology on 4..6 named leaves, every
binary internal labeling, and all legal ELRF edits. The tested quartet is
0,1,2,3; all other leaves are retained as possible neutral branches.
This checker imports neither the Lean word model nor the formula solver.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path


Graph = dict[int, set[int]]


def copy_graph(g: Graph) -> Graph:
    return {v: set(ns) for v, ns in g.items()}


def edge(g: Graph, u: int, v: int) -> None:
    g.setdefault(u, set()).add(v)
    g.setdefault(v, set()).add(u)


def unedge(g: Graph, u: int, v: int) -> None:
    g[u].remove(v)
    g[v].remove(u)


def path(g: Graph, source: int, target: int) -> list[int]:
    parent = {source: source}
    queue = [source]
    for u in queue:
        if u == target:
            break
        for v in g[u]:
            if v not in parent:
                parent[v] = u
                queue.append(v)
    assert target in parent
    answer = [target]
    while answer[-1] != source:
        answer.append(parent[answer[-1]])
    return answer[::-1]


def topology_key(g: Graph) -> tuple[int, ...]:
    """Internal clades after rooting at the named leaf 0; IDs are irrelevant."""
    parent = {0: 0}
    order = [0]
    for u in order:
        for v in g[u]:
            if v not in parent:
                parent[v] = u
                order.append(v)
    masks = {}
    for u in reversed(order):
        masks[u] = (1 << u) if u >= 0 else 0
        for v in g[u]:
            if parent.get(v) == u and v != u:
                masks[u] |= masks[v]
    return tuple(sorted(masks[v] for v in g if v < 0))


def all_topologies(max_leaves: int) -> dict[int, list[Graph]]:
    base: Graph = {-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}
    levels = {3: [base]}
    for n in range(4, max_leaves + 1):
        found = {}
        for g in levels[n - 1]:
            # Deleting the newest leaf either leaves a valid internal node,
            # or suppresses one degree-two node. These invert both cases.
            for u in g:
                if u < 0:
                    h = copy_graph(g)
                    edge(h, u, n - 1)
                    found[topology_key(h)] = h
            for u, v in [(u, v) for u in g for v in g[u] if u < v]:
                h = copy_graph(g)
                w = min(g) - 1
                unedge(h, u, v)
                edge(h, u, w)
                edge(h, w, v)
                edge(h, w, n - 1)
                found[topology_key(h)] = h
        levels[n] = list(found.values())
    return levels


def quartet_core(g: Graph, colors: dict[int, int]) -> tuple[int | None, tuple[int, ...]]:
    steiner: Graph = defaultdict(set)
    for target in (1, 2, 3):
        p = path(g, 0, target)
        for u, v in zip(p, p[1:]):
            edge(steiner, u, v)
    branch = [v for v in steiner if len(steiner[v]) >= 3]
    if len(branch) == 1:
        assert len(steiner[branch[0]]) == 4
        return None, (colors[branch[0]],)
    assert len(branch) == 2
    p, q = branch
    central = path(steiner, p, q)
    assert len(central) >= 2
    # Orient the central word toward the side containing terminal zero.
    blocked = frozenset(central[:2])
    seen = {p}
    queue = [p]
    for u in queue:
        for v in steiner[u]:
            if frozenset((u, v)) != blocked and v not in seen:
                seen.add(v)
                queue.append(v)
    side = {v for v in seen if v in (0, 1, 2, 3)}
    assert len(side) == 2
    if 0 not in side:
        side = {0, 1, 2, 3} - side
        central.reverse()
    shape = sum(1 << v for v in side)
    assert shape in (3, 5, 9)
    return shape, tuple(colors[v] for v in central)


def opposite_runs(word: tuple[int, ...], color: int) -> int:
    return sum(a != color and (i == 0 or word[i - 1] == color)
               for i, a in enumerate(word))


def one_stutter(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    if a == b:
        return True
    if len(a) > len(b):
        a, b = b, a
    return len(b) == len(a) + 1 and any(
        b[i] == b[i + 1] and b[:i] + b[i + 1:] == a
        for i in range(len(b) - 1)
    )


def edits(g: Graph, colors: dict[int, int]):
    for u in g:
        if u >= 0:
            continue
        new_colors = dict(colors)
        new_colors[u] ^= 1
        yield "flip", g, new_colors
        for v in g[u]:
            if v >= 0 or u >= v or colors[u] != colors[v]:
                continue
            h = copy_graph(g)
            unedge(h, u, v)
            for w in list(h[v]):
                unedge(h, v, w)
                edge(h, u, w)
            del h[v]
            new_colors = dict(colors)
            del new_colors[v]
            yield "contract", h, new_colors
        neighbors = sorted(g[u])
        for count in range(2, len(neighbors) - 1):
            for subset in combinations(neighbors, count):
                if neighbors[0] not in subset:
                    continue  # one representative of each unordered partition
                h = copy_graph(g)
                v = min(g) - 1
                for w in subset:
                    unedge(h, u, w)
                    edge(h, v, w)
                edge(h, u, v)
                new_colors = dict(colors)
                new_colors[v] = colors[u]
                yield "expand", h, new_colors


def verify(max_leaves: int = 6) -> dict:
    report = {"topologies": {}, "colored_states": 0, "topology_edits": 0,
              "flips": 0, "shape_changes": 0, "result": "PASS"}
    for n, trees in all_topologies(max_leaves).items():
        if n < 4:
            continue
        report["topologies"][str(n)] = len(trees)
        for g in trees:
            internal = sorted(v for v in g if v < 0)
            for labels in product((0, 1), repeat=len(internal)):
                colors = dict(zip(internal, labels))
                shape, word = quartet_core(g, colors)
                report["colored_states"] += 1
                for kind, h, changed in edits(g, colors):
                    new_shape, new_word = quartet_core(h, changed)
                    if kind == "flip":
                        report["flips"] += 1
                        assert shape == new_shape and len(word) == len(new_word)
                        assert sum(a != b for a, b in zip(word, new_word)) <= 1
                        for color in (0, 1):
                            assert abs(opposite_runs(word, color) -
                                       opposite_runs(new_word, color)) <= 1
                    else:
                        report["topology_edits"] += 1
                        assert one_stutter(word, new_word), (kind, word, new_word)
                        for color in (0, 1):
                            assert opposite_runs(word, color) == opposite_runs(new_word, color)
                        if shape != new_shape:
                            report["shape_changes"] += 1
                            assert shape is None or new_shape is None
    report["scope"] = "All named unrooted phylogenetic topologies and binary internal labels; fixed quartet 0,1,2,3; all legal local ELRF edits."
    report["lean_compilation"] = "not run"
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-leaves", type=int, default=6)
    args = parser.parse_args()
    assert 4 <= args.max_leaves <= 7
    result = verify(args.max_leaves)
    text = json.dumps(result, indent=2) + "\n"
    Path(__file__).with_name("quartet_projection_verification.json").write_text(text)
    print(text, end="")
