"""Check path vectors, matching costs, and inverse reductions independently."""

from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "implementation"))
from align import Network, align, overlay, overlay_dot


def path_vectors(graph, labels):
    target_labels = {graph.leaves[label]: i for i, label in enumerate(labels)}
    counts = {}
    for start in graph.order:
        stack = [start]
        vector = [0] * len(labels)
        while stack:
            v = stack.pop()
            if v in target_labels:
                vector[target_labels[v]] += 1
            else:
                stack.extend(head for tail, head in graph.arcs if tail == v)
        counts[start] = tuple(vector)
    return counts


def optimum(a, b, gap):
    labels = tuple(a.leaves)
    va, vb = path_vectors(a, labels), path_vectors(b, labels)
    assert va == a.mu(labels) and vb == b.mu(labels)

    def cost(left, right):
        return min(2 * gap, sum(abs(x - y) for x, y in zip(va[left], vb[right], strict=True)))

    left = tuple(set(a.order) - {a.root, *a.leaves.values()})
    right = frozenset(set(b.order) - {b.root, *b.leaves.values()})

    @cache
    def search(i, remaining):
        if i == len(left):
            return gap * len(remaining)
        options = [gap + search(i + 1, remaining)]
        options.extend(cost(left[i], v) + search(i + 1, remaining - {v})
                       for v in remaining)
        return min(options)

    return cost(a.root, b.root) + search(0, right)


def rename(graph):
    names = {v: i + 100 for i, v in enumerate(reversed(graph.order))}
    return Network.from_arcs(((names[u], names[v]) for u, v in graph.arcs),
                             {names[v]: label for label, v in graph.leaves.items()})


def with_reticulation(graph, left, right, split_left):
    x, y = graph.leaves[left], graph.leaves[right]
    (u,) = graph.parents[x]
    (v,) = graph.parents[y]
    h = max(graph.order) + 1
    arcs = (graph.arcs - {(v, y)}) | {(v, h), (h, y)}
    if split_left:
        arcs = (arcs - {(u, x)}) | {(u, h + 1), (h + 1, x), (h + 1, h)}
    else:
        arcs |= {(u, h)}
    return Network.from_arcs(arcs, {v: key for key, v in graph.leaves.items()})


def graph_family():
    taxa = {1: "á", 2: "b", 3: "c", 4: "d"}
    tree = Network.from_arcs(((0, 5), (0, 6), (5, 1), (5, 2), (6, 3), (6, 4)), taxa)
    graphs = [tree]
    for left, right in product(taxa.values(), repeat=2):
        if left == right:
            continue
        for split_left in (False, True):
            try:
                candidate = with_reticulation(tree, left, right, split_left)
            except ValueError:
                continue
            graphs.append(candidate)
    return graphs


def main():
    family = graph_family()
    assert len(family) > 1
    for original in family:
        renamed = rename(original)
        score, pairs = align(original, renamed)
        assert score == 0
        assert {(pairs[u], pairs[v]) for u, v in original.arcs} == renamed.arcs
    for a, b in product(family, repeat=2):
        for gap in (1, 3):
            score, pairs = align(a, b, gap)
            assert score == optimum(a, b, gap)
            _, arcs, labels, left, right = overlay(a, b, pairs)
            for graph, positions, bit in ((a, left, 1), (b, right, 2)):
                back = {i: vertex for vertex, i in positions.items()}
                assert {(back[u], back[v]) for (u, v), flag in arcs.items() if bit & flag} == graph.arcs
                assert {labels[positions[v]]: v for v in graph.leaves.values()} == graph.leaves
            assert 'label="á"' in overlay_dot(a, b, pairs)
    graph = family[0]
    try:
        overlay(graph, graph, {graph.root: graph.root, 5: 5, 6: 5})
    except ValueError:
        pass
    else:
        raise AssertionError("Expected a non-injective alignment to be rejected")
    print("Independent path enumeration, matching, arc recovery and input checks passed.")


if __name__ == "__main__":
    main()
