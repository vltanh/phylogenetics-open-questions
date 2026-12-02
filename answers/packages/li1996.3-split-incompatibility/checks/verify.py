"""Check the split certificates against the graph of explicit NNI moves."""
import argparse
from collections import deque
from itertools import combinations, permutations


def edge(a, b):
    return (min(a, b), max(a, b))


def split_set(edges, n):
    """Represent each split by the bit mask on the side omitting taxon 0."""
    adj = adjacency(edges)
    nontrivial = set()
    for a, b in edges:
        if a < n or b < n:
            continue
        stack = [(a, b)]
        mask = 0
        while stack:
            node, parent = stack.pop()
            if node < n:
                mask |= 1 << node
            stack.extend((other, node) for other in adj[node] if other != parent)
        if mask & 1:
            mask ^= (1 << n) - 1
        nontrivial.add(mask)
    return frozenset(nontrivial)


def adjacency(edges):
    result = {}
    for a, b in edges:
        result.setdefault(a, []).append(b)
        result.setdefault(b, []).append(a)
    return result


def all_trees(n):
    trees = [frozenset(edge(tip, n) for tip in range(3))]
    for leaf in range(3, n):
        new_trees = []
        internal = n + leaf - 2
        for current in trees:
            for a, b in current:
                new_trees.append(
                    (current - {edge(a, b)}) | {edge(internal, x) for x in (leaf, a, b)}
                )
        trees = new_trees
    return trees


def nni_neighbors(edges, n):
    adj = adjacency(edges)
    for u, v in edges:
        if u < n or v < n:
            continue
        a = next(x for x in adj[u] if x != v)
        for c in adj[v]:
            if c == u:
                continue
            yield (edges - {edge(u, a), edge(v, c)}) | {edge(u, c), edge(v, a)}


def incompatible(a, b):
    intersection = a & b
    return intersection != 0 and intersection != a and intersection != b


def conflict_graph(source, target):
    return {
        b: {a for a in source - target if incompatible(a, b)}
        for b in target - source
    }


def peel(graph):
    """Return source/target split replacements, or None if no full peel exists."""
    pending = {b: set(neighbors) for b, neighbors in graph.items()}
    target_neighbors = {}
    for b, neighbors in pending.items():
        for a in neighbors:
            target_neighbors.setdefault(a, []).append(b)
    queue = deque(b for b, neighbors in pending.items() if len(neighbors) == 1)
    moves = []
    while queue:
        b = queue.popleft()
        if len(pending.get(b, ())) != 1:
            continue
        a = pending.pop(b).pop()
        moves.append((a, b))
        for other in target_neighbors.pop(a):
            if other not in pending:
                continue
            pending[other].remove(a)
            if len(pending[other]) == 1:
                queue.append(other)
    return moves if not pending else None


def maximum_unique_size(graph, source):
    """Small exhaustive oracle via induced perfect matching counts."""
    targets = sorted(graph)
    sources = sorted(source)
    for size in range(len(targets), 0, -1):
        for right in combinations(targets, size):
            for left in combinations(sources, size):
                count = 0
                for ordering in permutations(left):
                    if all(a in graph[b] for a, b in zip(ordering, right)):
                        count += 1
                        if count == 2:
                            break
                if count == 1:
                    return size
    return 0


def distances(neighbors, start):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        here = queue.popleft()
        for nxt in neighbors[here]:
            if nxt not in dist:
                dist[nxt] = dist[here] + 1
                queue.append(nxt)
    return dist


def check_size(n):
    trees = {split_set(tree, n): tree for tree in all_trees(n)}
    expected = 1
    for leaf in range(3, n):
        expected *= 2 * leaf - 3
    assert len(trees) == expected
    neighbors = {
        splits: {split_set(other, n) for other in nni_neighbors(tree, n)}
        for splits, tree in trees.items()
    }
    exact_count = 0
    strengthened_count = 0
    for source in trees:
        assert len(neighbors[source]) == 2 * (n - 3)
        dist = distances(neighbors, source)
        assert len(dist) == len(trees)
        for target, distance in dist.items():
            old_splits = source - target
            k = len(old_splits)
            graph = conflict_graph(source, target)
            maximum = maximum_unique_size(graph, old_splits)
            lower = 2 * k - maximum
            assert k <= lower <= distance
            moves = peel(graph)
            assert (distance == k) == (maximum == k) == (moves is not None)
            if moves is not None:
                current = source
                for a, b in moves:
                    updated = (current - {a}) | {b}
                    assert updated in neighbors[current]
                    current = updated
                assert current == target
                exact_count += 1
            if lower > k:
                strengthened_count += 1
    print(
        f"n={n}: {len(trees)} trees, {len(trees)**2} ordered pairs, "
        f"{exact_count} attain k, {strengthened_count} have a stronger lower bound"
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-leaves", type=int, choices=range(3, 8), default=6)
    args = parser.parse_args()
    for n in range(3, args.max_leaves + 1):
        check_size(n)


if __name__ == "__main__":
    main()
