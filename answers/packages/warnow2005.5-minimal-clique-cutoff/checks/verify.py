"""Exact integer checks for the cutoff and chordal-completion bounds."""

from functools import cache
from itertools import combinations, permutations, product
from random import Random


@cache
def trees(n):
    if n == 3:
        return (((0, -1), (1, -1), (2, -1)),)
    result = []
    internal = 2 - n
    for edges in trees(n - 1):
        for a, b in edges:
            remainder = tuple(edge for edge in edges if edge != (a, b))
            result.append(remainder + ((a, internal), (b, internal), (n - 1, internal)))
    return tuple(result)


def tree_distances(n, edges, weights):
    graph = {}
    for (a, b), weight in zip(edges, weights, strict=True):
        graph.setdefault(a, {})[b] = weight
        graph.setdefault(b, {})[a] = weight
    distances = {}
    for start in range(n):
        todo = [(start, None, 0)]
        while todo:
            v, prev, distance = todo.pop()
            if v > start:
                distances[start, v] = distance
            todo.extend((u, v, distance + weight)
                        for u, weight in graph[v].items() if u != prev)
    return distances


def split(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def quartet_calls(d, leaves):
    a, b, c, e = leaves
    choices = [split(a, b, c, e), split(a, c, b, e), split(a, e, b, c)]
    scores = [sum(d[edge] for edge in pairing) for pairing in choices]
    return {pairing for pairing, score in zip(choices, scores, strict=True)
            if score == min(scores)}


def quartet_records(n, distances):
    return [
        (max(distances[pair] for pair in combinations(taxa, 2)), quartet_calls(distances, taxa))
        for taxa in combinations(range(n), 4)
    ]


@cache
def inference_rules(n):
    rules = set()
    for leaves in combinations(range(n), 5):
        for a, b, c, d, e in permutations(leaves):
            first = split(a, b, c, d)
            second = split(a, c, d, e)
            rules.add((first, second, split(a, b, c, e)))
            rules.add((first, second, split(a, b, d, e)))
            rules.add((first, second, split(b, c, d, e)))
            rules.add((first, split(a, b, c, e), split(a, b, d, e)))
    return tuple(rules)


def closure(n, observed):
    result = set(observed)
    while True:
        new = {out for a, b, out in inference_rules(n) if a in result and b in result}
        if new <= result:
            return frozenset(result)
        result.update(new)


def records_at(records, q):
    return set().union(*(splits for width, splits in records if width <= q))


def all_topologies(n):
    return [frozenset(records_at(quartet_records(n, tree_distances(n, tree, [1] * len(tree))),
                                 n + 1))
            for tree in trees(n)]


def known_depth(edges, distances):
    graph = {}
    for a, b in edges:
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)

    def leaves_in(v, parent):
        if v >= 0:
            return {v}
        return set().union(*(leaves_in(u, v) for u in graph[v] if u != parent))

    barriers = []
    for u, v in edges:
        if max(u, v) >= 0:
            continue
        arms = [leaves_in(a, u) for a in graph[u] if a != v]
        arms.extend(leaves_in(a, v) for a in graph[v] if a != u)
        barriers.append(min(max(distances[pair] for pair in combinations(sorted(reps), 2))
                            for reps in product(*arms)))
    assert barriers
    return max(barriers)


def first_complete(n, d):
    records = quartet_records(n, d)
    target_size = len(records)
    for q in sorted(set(d.values())):
        result = closure(n, records_at(records, q))
        supports = {tuple(sorted(pairing[0] + pairing[1])) for pairing in result}
        if len(supports) != len(result):
            return q, None
        if len(result) == target_size:
            return q, result
    raise AssertionError("No complete cutoff")


def threshold_edges(d, cutoff):
    return {edge for edge, value in d.items() if value <= cutoff}


def check():
    rng = Random(225)
    instances = 0
    for n in (4, 5, 6, 7):
        topology = all_topologies(n)
        for _ in range(12):
            edges = rng.choice(trees(n))
            weights = [rng.randrange(3, 11) for _ in edges]
            d_true = tree_distances(n, edges, weights)
            depth = known_depth(edges, d_true)
            records = quartet_records(n, d_true)
            reference = frozenset(records_at(records, max(d_true.values())))
            assert first_complete(n, d_true) == (depth, reference)
            below = [tree for tree in topology if records_at(records, depth - 1) <= tree]
            assert len(below) >= 2
            valid = [tree for tree in topology if records_at(records, depth) <= tree]
            assert valid == [reference]
            perturbed = {pair: value + rng.randrange(-1, 2)
                         for pair, value in d_true.items()}
            for pair, value in d_true.items():
                if value > depth + 4:
                    perturbed[pair] += 100  # Unrestricted far distances.
            q, result = first_complete(n, perturbed)
            assert result == reference and depth - 1 <= q <= depth + 1
            oracle = threshold_edges(d_true, q + 1)
            start = threshold_edges(perturbed, q)
            upper = threshold_edges(perturbed, q + 2)
            assert start <= oracle <= upper
            assert upper <= threshold_edges(d_true, depth + 4)
            for shift in (-1, 1):
                shifted = {pair: value + shift for pair, value in d_true.items()}
                assert first_complete(n, shifted) == (depth + shift, reference)
            instances += 1
    return instances


def check_sharp_fill():
    edges = ((0, -1), (1, -2), (-1, -2), (3, -2), (2, -3),
             (4, -3), (-1, -4), (-3, -4), (5, -4))
    weights = [8, 5, 9, 5, 9, 9, 6, 7, 9]
    true = tree_distances(6, edges, weights)
    observed = dict(zip(combinations(range(6), 2),
                        [21, 30, 22, 29, 24, 37, 11, 35, 29,
                         35, 17, 24, 37, 28, 26], strict=True))
    assert max(abs(true[pair] - value) for pair, value in observed.items()) == 1
    q, result = first_complete(6, observed)
    assert result in all_topologies(6) and q == 35
    assert known_depth(edges, true) == 36
    cycle_pairs = set(combinations([1, 2, 3, 4], 2))
    missing = cycle_pairs - threshold_edges(observed, q)
    assert missing == {(1, 2), (3, 4)}
    assert {observed[pair] for pair in missing} == {q + 2}


if __name__ == "__main__":
    count = check()
    check_sharp_fill()
    print(f"Checked exact cutoff, short-distance noise and chordal witness on {count} trees."
          " Verified the induced cycle attaining the fill-width bound.")
