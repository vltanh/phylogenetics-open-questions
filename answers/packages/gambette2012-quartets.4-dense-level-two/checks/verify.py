"""Check the construction with vertex-disjoint paths, independent of the reduction."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

from reduce import anchor_pairs, anchor_profile, colored_arms, dense_instance, pairing, two_per_cell_instance


def reachable(graph, source, destination, blocked):
    seen = set(blocked) | {source}
    todo = [source]
    while todo:
        node = todo.pop()
        if node == destination:
            return True
        additional = graph[node] - seen
        seen.update(additional)
        todo.extend(additional)
    return False


@lru_cache(None)
def little_theta(distribution):
    graph = defaultdict(set)
    for arm in distribution:
        chain = (-1,) + arm + (-2,)
        for a, b in zip(chain, chain[1:]):
            graph[a].add(b)
            graph[b].add(a)
    return graph


def disjoint(graph, quartet):
    (a, b), (c, d) = quartet
    todo = [(a, {a})]
    while todo:
        node, used = todo.pop()
        if node == b:
            if reachable(graph, c, d, used):
                return True
        else:
            for neighbor in graph[node] - used - {c, d}:
                todo.append((neighbor, used | {neighbor}))
    return False


def displayed(sides, quartet):
    leaves = sorted(x for pair in quartet for x in pair)
    pos = {x: i for i, x in enumerate(leaves)}
    induced = tuple(tuple(pos[x] for x in side if x in pos) for side in sides)
    local_quartet = tuple(tuple(pos[x] for x in pair) for pair in quartet)
    return disjoint(little_theta(induced), local_quartet)


def check():
    ordinary = 0
    for n in range(5):
        pairs = tuple(combinations(range(n), 2))
        colors_and_incompatible = []
        for colors in product(range(3), repeat=n):
            sides = colored_arms(colors)
            assert all(displayed(sides, q) for q in dense_instance(n, ()))
            assert all(displayed(sides, q) for q in two_per_cell_instance(n, ()))
            incompatible = {e for e in pairs if not all(
                displayed(sides, q) for q in dense_instance(n, (e,)))}
            sparse_incompatible = {e for e in pairs if not all(
                displayed(sides, q) for q in two_per_cell_instance(n, (e,)))}
            assert sparse_incompatible == incompatible
            assert incompatible == {e for e in pairs if colors[e[0]] == colors[e[1]]}
            colors_and_incompatible.append(incompatible)
            ordinary += 1
        for bits in range(1 << len(pairs)):
            edges = {e for i, e in enumerate(pairs) if bits & (1 << i)}
            graph_colorable = any(all(c[u] != c[v] for u, v in edges)
                                  for c in product(range(3), repeat=n))
            theta_possible = any(choices.isdisjoint(edges) for choices in colors_and_incompatible)
            assert graph_colorable == theta_possible

    # Put two variables anywhere, including beyond the anchors or in reversed order.
    # Keep the specified anchor order so that it is a valid anchor witness.
    arbitrary = 0
    n = 2
    pairs = anchor_pairs(n)
    for color_x, color_y in product(range(3), repeat=2):
        arms = []
        for i, (a, b) in enumerate(pairs):
            leaves = (a, b) + tuple(x for x, color in [(3, color_x), (4, color_y)] if color == i)
            arms.append(tuple(s for s in permutations(leaves) if s.index(a) < s.index(b)))
        for sides in product(*arms):
            assert all(displayed(sides, q) for q in anchor_profile(n))
            required = [q for a, b in pairs for q in (pairing(a, 3, b, 4), pairing(a, 4, b, 3))]
            if all(displayed(sides, q) for q in required):
                assert color_x != color_y
            arbitrary += 1

    thinned = two_per_cell_instance(0, ())
    good = 0
    count = 0
    for perm in permutations(range(6)):
        for i in range(7):
            for j in range(i, 7):
                sides = (perm[:i], perm[i:j], perm[j:])
                count += 1
                if all(displayed(sides, q) for q in thinned):
                    assert tuple(sorted(tuple(sorted(side)) for side in sides)) == anchor_pairs(0)
                    good += 1
    assert (count, good) == (20160, 12)

    for n in range(8):
        table = two_per_cell_instance(n, combinations(range(n), 2))
        counts = Counter(tuple(sorted(a + b)) for a, b in table)
        assert len(counts) == len(list(combinations(range(n + 6), 4)))
        assert set(counts.values()) <= {1, 2}

    print(f"Verified {count} six-anchor arm layouts, exactly {good} accepted.")
    print(f"Verified {ordinary} ordered colorings and {arbitrary} arbitrary two-vertex placements.")


if __name__ == "__main__":
    check()
