"""Deterministic exact-arithmetic checks on synthetic weighted trees."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from matching import pair, reconstruct


def all_topologies(n):
    """Enumerate leaf insertions, giving each unrooted binary topology once."""
    current = [[(n, 0), (n, 1), (n, 2)]]
    for leaf in range(3, n):
        join = n + leaf - 2
        current = [
            [edge for edge in tree if edge != (u, v)] + [(join, u), (join, v), (join, leaf)]
            for tree in current
            for u, v in tree
        ]
    return current


def adjacency(edges):
    tree = {}
    for (u, v), weight in edges.items():
        tree.setdefault(u, {})[v] = weight
        tree.setdefault(v, {})[u] = weight
    return tree


def metric(tree, n):
    result = {}
    for source in range(n):
        stack = [(source, None, 0)]
        while stack:
            vertex, previous, distance = stack.pop()
            if source < vertex < n:
                result[source, vertex] = distance
            for neighbor, weight in tree[vertex].items():
                if neighbor != previous:
                    stack.append((neighbor, vertex, distance + weight))
    return result


def graph_metric(tree, n):
    return metric({u: dict.fromkeys(neighbors, 1) for u, neighbors in tree.items()}, n)


def matchings(leaves):
    if not leaves:
        yield ()
        return
    first, *rest = leaves
    yield from matchings(rest)
    for index, second in enumerate(rest):
        for suffix in matchings(rest[:index] + rest[index + 1:]):
            yield ((first, second), *suffix)


def obs(table, missing):
    return {cord: value for cord, value in table.items() if cord not in missing}


def check_exact():
    count = 0
    for n in range(4, 7):
        masks = list(matchings(list(range(n))))
        for graph in all_topologies(n):
            truth = graph_metric(adjacency(dict.fromkeys(graph, 1)), n)
            distances = metric(adjacency({e: k % 5 + 1 for k, e in enumerate(graph)}), n)
            for missing in masks:
                assert graph_metric(reconstruct(n, obs(distances, missing)), n) == truth
                count += 1
    return count


def check_noise():
    rng = Random(731)
    count = 0
    for n in range(4, 11):
        masks = list(matchings(list(range(n))))
        for _ in range(40):
            edges = [(n, 0), (n, 1), (n, 2)]
            for leaf in range(3, n):
                join = n + leaf - 2
                u, v = rng.choice(edges)
                edges.remove((u, v))
                edges.extend([(join, u), (join, v), (join, leaf)])
            truth = graph_metric(adjacency(dict.fromkeys(edges, 1)), n)
            weights = {e: rng.randint(9, 18) if min(e) >= n else rng.randint(1, 20) for e in edges}
            distances = metric(adjacency(weights), n)
            missing = rng.choice(masks)
            perturbed = {cord: d + rng.randint(-2, 2) for cord, d in obs(distances, missing).items()}
            assert graph_metric(reconstruct(n, perturbed, 2), n) == truth
            count += 1

    for edges in all_topologies(4):
        truth = graph_metric(adjacency(dict.fromkeys(edges, 1)), 4)
        distances = metric(adjacency(dict.fromkeys(edges, 5)), 4)
        for missing in matchings(list(range(4))):
            observed = obs(distances, missing)
            for signs in product((-1, 1), repeat=len(observed)):
                noisy = {cord: distance + sign for (cord, distance), sign in zip(observed.items(), signs)}
                assert graph_metric(reconstruct(4, noisy, 1), 4) == truth
                count += 1
    return count


def quartet(split, lengths, central):
    edges = {(4 + side, leaf): lengths[leaf] for side, leaves in enumerate(split) for leaf in leaves}
    edges[4, 5] = central
    return edges


def graft(tree, n):
    # Replace quartet leaf 2 with a rooted caterpillar, retaining its incident length.
    if n == 4:
        return tree
    new = {}
    graft_root = n + 2
    for (u, v), weight in tree.items():
        new[{4: n, 5: n + 1}.get(u, u), {2: graft_root, 4: n, 5: n + 1}.get(v, v)] = weight
    leaves = [2, *range(4, n)]
    for index, leaf in enumerate(leaves[:-2]):
        new[graft_root + index, leaf] = 1
        new[graft_root + index, graft_root + index + 1] = 1
    for leaf in leaves[-2:]:
        new[graft_root + len(leaves) - 2, leaf] = 1
    return new


def check_obstructions():
    exact = [
        quartet(((0, 1), (2, 3)), [1, 1, 2, 1], 1),
        quartet(((0, 2), (1, 3)), [1, 2, 1, 1], 1),
    ]
    sharp = [
        quartet(((0, 1), (2, 3)), [2, 2, 2, 2], 1),
        quartet(((0, 2), (1, 3)), [3, 3, Fraction(3, 2), Fraction(3, 2)], 1),
    ]
    for n in range(4, 13):
        # Graft above leaf 3 for the adjacent-pair obstruction, avoiding the missing pair endpoints.
        shifted_exact = [{(u, {2: 3, 3: 2}.get(v, v)): d for (u, v), d in t.items()} for t in exact]
        t1, t2 = [graft(tree, n) for tree in shifted_exact]
        d1, d2 = [metric(adjacency(t), n) for t in (t1, t2)]
        assert obs(d1, {(0, 1), (0, 3)}) == obs(d2, {(0, 1), (0, 3)})
        assert graph_metric(adjacency(t1), n) != graph_metric(adjacency(t2), n)

        t1, t2 = [graft(tree, n) for tree in sharp]
        d1, d2 = [metric(adjacency(t), n) for t in (t1, t2)]
        for tree in (t1, t2):
            assert min(length for (u, v), length in tree.items() if min(u, v) >= n) == 1
        assert graph_metric(adjacency(t1), n) != graph_metric(adjacency(t2), n)
        for cord in obs(d1, {(0, 1)}):
            midpoint = Fraction(d1[cord] + d2[cord], 2)
            assert abs(d1[cord] - midpoint) <= Fraction(1, 4)
            assert abs(d2[cord] - midpoint) <= Fraction(1, 4)
    return 18


if __name__ == "__main__":
    print(f"{check_exact()} exact reconstructions")
    print(f"{check_noise()} bounded-error reconstructions")
    print(f"{check_obstructions()} exact rational obstruction checks")
