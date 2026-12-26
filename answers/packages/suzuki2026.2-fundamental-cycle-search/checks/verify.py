"""Cross-check the certificate and solver against exhaustive support search."""

from collections import defaultdict
from itertools import combinations, product
import random

from recognize import adjacency, blocks, path_masks, solve, validate


def direct_level(arcs):
    """Independent small oracle: test every induced subgraph for two-connectivity."""
    neighbors = defaultdict(set)
    for u, v in arcs:
        neighbors[u].add(v)
        neighbors[v].add(u)
    vertices = sorted(neighbors)
    best = 0
    for size in range(3, len(vertices) + 1):
        for subset in combinations(vertices, size):
            present = set(subset)
            edge_count = sum(len(neighbors[v] & present) for v in present) // 2
            rank = edge_count - size + 1
            if rank <= best:
                continue
            for deleted in present:
                survivor = present - {deleted}
                reached = {next(iter(survivor))}
                stack = list(reached)
                while stack:
                    new = neighbors[stack.pop()] & survivor - reached
                    reached.update(new)
                    stack.extend(new)
                if reached != survivor:
                    break
            else:
                best = rank
    return best


def overlap_level(root, tree, chords):
    masks = path_masks(root, tree)
    pending = [masks[u] ^ masks[v] for u, v in chords]
    best = 0
    while pending:
        union, size = pending.pop(), 1
        repeat = True
        while repeat:
            repeat = False
            for i in range(len(pending) - 1, -1, -1):
                if pending[i] & union:
                    union |= pending.pop(i)
                    size += 1
                    repeat = True
        best = max(best, size)
    return best


def verify_network(root, arcs, check_all_trees=True):
    incoming, outgoing = validate(root, arcs)
    original_nonleaves = {u for u, _ in arcs}
    incoming_choices = [tuple(x) for x in incoming.values() if x]
    best = len(arcs)
    count = 0
    for selected in product(*[
            (x,) if len(x) == 1 else ((x[0],), (x[1],), x)
            for x in incoming_choices]):
        support = [edge for inc in selected for edge in inc]
        if {u for u, _ in support} != original_nonleaves:
            continue
        level = direct_level(support)
        best = min(best, level)
        oracle = max(
            (len(block) - len({v for e in block for v in e}) + 1
             for block in blocks(root, support)),
            default=0,
        )
        assert oracle == level
        if not check_all_trees:
            continue
        for tree in product(*selected):
            chords = set(support) - set(tree)
            assert overlap_level(root, tree, chords) == level
            count += 1
    result = solve(root, arcs)
    assert (result is not None) == (best <= 1), (arcs, result, best)
    if result is not None:
        assert len(result) == len(set(result)) and set(result) <= set(arcs)
        remaining = validate(root, result)
        assert {u for u, _ in result} == original_nonleaves
        assert set(remaining[0]) == set(incoming)
        assert direct_level(result) <= 1
    return best, count


def small_networks():
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        for bits in range(1 << len(edges)):
            arcs = [edge for i, edge in enumerate(edges) if bits >> i & 1]
            if len({v for _, v in arcs}) != n - 1:
                continue
            try:
                validate(0, arcs)
            except ValueError:
                continue
            yield arcs


def random_networks(amount):
    rng = random.Random(20261204)
    found = 0
    while found < amount:
        n = rng.randrange(7, 13)
        arcs = [edge for edge in combinations(range(n), 2) if rng.random() < 3 / n]
        if len({v for _, v in arcs}) != n - 1:
            continue
        try:
            validate(0, arcs)
        except ValueError:
            continue
        found += 1
        yield arcs


def main():
    classes = defaultdict(int)
    representations = count = binary = 0
    for arcs in [*small_networks(), *random_networks(100)]:
        result, checked = verify_network(0, arcs)
        classes[result] += 1
        representations += checked
        count += 1
        inc, out = adjacency(arcs)
        binary += all((len(inc[u]), len(out[u])) in {(1, 2), (2, 1)}
                      for u in (set(inc) & set(out)) - {0})
    # Each arc is forced, and the overlapping triangles have total rank two.
    forced_overlap = [(0, 1), (0, 5), (5, 2), (1, 6), (6, 2),
                      (1, 7), (7, 3), (2, 3), (3, 4)]
    assert verify_network(0, forced_overlap)[0] == 2

    # Two triangles share a degree-four vertex. Their paths touch only at a vertex.
    figure_eight = [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5)]
    assert direct_level(figure_eight) == 1
    assert overlap_level(0, [(i, i + 1) for i in range(5)], [(0, 2), (2, 4)]) == 1
    assert verify_network(0, figure_eight)[0] == 0

    # Each binary block has two support trees, independently of all the others.
    chain = []
    length = 2000
    for i in range(length):
        t = 6 * i
        chain.extend([(t, t + 1), (t, t + 2), (t + 1, t + 3), (t + 2, t + 3),
                      (t + 1, t + 4), (t + 2, t + 5), (t + 3, t + 6)])
    support = solve(0, chain)
    assert support is not None and len(support) == len(chain) - length
    assert all(len(b) == 1 for b in blocks(0, support))

    print(f"{count} rooted networks, including {binary} binary inputs")
    print(f"{representations} support and arborescence pairs, levels {dict(sorted(classes.items()))}")
    print("Forced level-two, degree-four articulation and 2,000-block chain checks passed")


if __name__ == "__main__":
    main()
