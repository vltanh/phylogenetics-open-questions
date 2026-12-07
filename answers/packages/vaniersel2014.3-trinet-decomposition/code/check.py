"""Deterministic synthetic checks against decomposing the original graph."""

from collections import Counter
from itertools import combinations, product
from random import Random

from decompose import (
    Network, adjacency, blocks, chains, decompose, lowest_stable_ancestor,
    normalize, project, reach,
)


def isomorphic(first, second, *, labels=True):
    if len(first.vertices) != len(second.vertices) or len(first.arcs) != len(second.arcs):
        return False
    left, left_parents = adjacency(first.arcs)
    right, right_parents = adjacency(second.arcs)
    left_names = {vertex: label for label, vertex in first.leaves.items()}
    right_names = {vertex: label for label, vertex in second.leaves.items()}

    def colors(graph, children, parents, names):
        return {
            v: (v == graph.root, len(children[v]), len(parents[v]), names.get(v) if labels else None)
            for v in graph.vertices
        }

    left_color = colors(first, left, left_parents, left_names)
    right_color = colors(second, right, right_parents, right_names)
    for _ in range(len(first.vertices)):
        def refine(colors, children, parents):
            return {
                v: (colors[v], tuple(sorted(colors[x] for x in children[v])),
                    tuple(sorted(colors[x] for x in parents[v])))
                for v in colors
            }

        # Color IDs make later refinements cheap and give comparable signatures.
        values = set(left_color.values()) | set(right_color.values())
        ids = {value: index for index, value in enumerate(values)}
        left_color = refine({v: ids[c] for v, c in left_color.items()}, left, left_parents)
        right_color = refine({v: ids[c] for v, c in right_color.items()}, right, right_parents)
        if Counter(left_color.values()) != Counter(right_color.values()):
            return False
        if len(set(left_color.values())) == len(values):
            break

    choices = {
        v: {w for w in second.vertices if right_color[w] == color}
        for v, color in left_color.items()
    }

    def search(mapped, used):
        if len(mapped) == len(choices):
            return True
        v = min(choices.keys() - mapped.keys(), key=lambda x: len(choices[x] - used))
        for w in choices[v] - used:
            if all((q in left[v]) == (z in right[w]) and (q in left_parents[v]) ==
                   (z in right_parents[w]) for q, z in mapped.items()):
                if search(mapped | {v: w}, used | {w}):
                    return True
        return False

    return search({}, set())


def dense_table(network):
    return {
        frozenset(labels): project(network, labels)
        for labels in combinations(network.leaves, 3)
    }


def check(network):
    assert lowest_stable_ancestor(network, network.leaves.keys()) == network.root
    graphs = dense_table(network)
    # The input restrictions have separate vertex names. Their original IDs
    # cannot serve as common graph vertices.
    for index, (key, graph) in enumerate(graphs.items(), 1):
        offset = index * (max(network.vertices) + 1)
        ids = {v: offset + i for i, v in enumerate(sorted(graph.vertices, reverse=True))}
        graphs[key] = Network(ids[graph.root], {(ids[u], ids[v]) for u, v in graph.arcs},
                              {x: ids[v] for x, v in graph.leaves.items()})
    hierarchy, observed_chains, local = decompose(graphs)
    partition = blocks(network)
    assert hierarchy == {b.labels for b in partition.values()}
    original_chains = chains(partition)
    for cluster, chain in original_chains.items():
        observed = observed_chains[cluster]
        assert len(observed) == len(chain), (cluster, len(chain), len(observed), network)
        for source, actual in zip(chain, observed):
            expected = Network(source.root, source.arcs | set(source.exits), {"*": source.exits[0][1]})
            assert isomorphic(expected, actual), (cluster, expected, actual)

    for block in partition.values():
        if len(block.exits) < 2:
            continue
        representatives, restrictions = local[block.labels]
        children = {min(partition[v].labels): partition[v].labels for _, v in block.exits}
        assert representatives == children
        labels = {min(partition[v].labels): v for _, v in block.exits}
        expected = Network(block.root, block.arcs | set(block.exits), labels)
        for selected, result in restrictions.items():
            direct = project(expected, selected)
            assert isomorphic(direct, result), (selected, direct, result, network)
    return len(graphs)


def random_tree(rng, count):
    leaves = {chr(97 + i): i for i in range(count)}
    available = list(leaves.values())
    arcs = set()
    for root in range(count, 2 * count - 1):
        for _ in range(2):
            index = rng.randrange(len(available))
            arcs.add((root, available.pop(index)))
        available.append(root)
    return Network(available[0], arcs, leaves)


def add_reticulation(rng, network):
    children, _ = adjacency(network.arcs)
    possible = sorted(network.arcs)
    for _ in range(40):
        (u, v), (a, b) = rng.sample(possible, 2)
        if u in reach(children, [b]):
            continue
        tail = max(network.vertices) + 1
        head = tail + 1
        arcs = (network.arcs - {(u, v), (a, b)}) | {
            (u, tail), (tail, v), (a, head), (head, b), (tail, head)
        }
        candidate = Network(network.root, arcs, dict(network.leaves))
        if lowest_stable_ancestor(candidate, candidate.leaves) == candidate.root:
            return candidate
    return network


def add_unary_blob(network, arc):
    u, v = arc
    root = max(network.vertices) + 1
    tree, retic1, retic2 = root + 1, root + 2, root + 3
    arcs = (network.arcs - {arc}) | {
        (u, root), (root, tree), (root, retic1), (tree, retic1), (tree, retic2),
        (retic1, retic2), (retic2, v),
    }
    return Network(network.root, arcs, dict(network.leaves))


def figure_one():
    """Four-leaf level-3 collision from van Iersel et al. 2022, Figure 1."""
    first = Network(0, {
        (0, 1), (0, 2), (1, 3), (1, 9), (2, 4), (2, 8),
        (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8),
        (6, 10), (7, 11), (8, 12),
    }, {"a": 9, "b": 10, "c": 11, "d": 12})
    second = Network(first.root, set(first.arcs), {
        label: first.leaves[other] for label, other in
        {"a": "a", "b": "d", "c": "c", "d": "b"}.items()
    })
    return first, second


def parity_network(parity, n=4):
    """Construct the binary H_i of Huber et al. 2015, Theorem 2."""
    words = [
        word for word in product((0, 1), repeat=n)
        if sum(word) and sum(word) % 2 == parity
    ]
    ids = {}

    def vertex(descriptor):
        return ids.setdefault(descriptor, len(ids))

    def prefix_arcs(key, words):
        return {
            (vertex((key, word[:i])), vertex((key, word[:i+1])))
            for word in words for i in range(n)
        }

    arcs = prefix_arcs("top", words)
    root = vertex(("top", ()))
    for word in words:
        positions = [j for j, digit in enumerate(word) if digit]
        parent = vertex(("top", word))
        for j in positions[:-1]:
            arcs.add((parent, vertex((j, word))))
            next_parent = vertex(("caterpillar", word, j))
            arcs.add((parent, next_parent))
            parent = next_parent
        arcs.add((parent, vertex((positions[-1], word))))

    leaves = {}
    for j in range(n):
        label = chr(97 + j)
        leaves[label] = vertex(("leaf", label))
        arcs |= {
            (younger, older) for older, younger in prefix_arcs(j, [w for w in words if w[j]])
        }
        arcs.add((vertex((j, ())), leaves[label]))
    return normalize(root, arcs, leaves)


def check_collision(first, second, *, labels):
    assert all(len(block.exits) == len(graph.leaves)
               for graph in (first, second) for block in blocks(graph).values() if block.arcs)
    assert not isomorphic(first, second, labels=labels)
    first_table, second_table = dense_table(first), dense_table(second)
    assert all(isomorphic(first_table[key], second_table[key]) for key in first_table)
    return check(first) + check(second)


def run():
    rng = Random(781346)
    tested = 0
    networks = 0
    for size in range(3, 10):
        for repeat in range(28):
            network = random_tree(rng, size)
            for _ in range(repeat % 10):
                network = add_reticulation(rng, network)
            for _ in range(repeat % 5):
                entries = sorted(arc for b in blocks(network).values() for arc in b.exits)
                network = add_unary_blob(network, rng.choice(entries))
            tested += check(network)
            networks += 1
    # A formerly redundant block between the root and a two-leaf cherry.
    case = Network(0, {(0, 1), (0, 4), (1, 2), (1, 3)}, {"a": 2, "b": 3, "c": 4})
    for _ in range(6):
        outgoing = next(arc for arc in case.arcs if arc[0] == 0 and arc[1] != 4)
        case = add_unary_blob(case, outgoing)
    tested += check(case)
    networks += 1

    tested += check_collision(*figure_one(), labels=True)
    parity_pair = parity_network(1), parity_network(0)
    all_leaf_ancestor_counts = []
    for graph in parity_pair:
        children, _ = adjacency(graph.arcs)
        all_leaf_ancestor_counts.append(sum(
            set(graph.leaves.values()) <= reach(children, [v]) for v in graph.vertices
        ))
    assert all_leaf_ancestor_counts == [3, 4]
    tested += check_collision(*parity_pair, labels=False)
    networks += 4
    print(f"{networks} original graph decompositions, {tested} induced trinets")
    print("Verified level-3 labelled collision and four-leaf unlabelled collision")


if __name__ == "__main__":
    run()
