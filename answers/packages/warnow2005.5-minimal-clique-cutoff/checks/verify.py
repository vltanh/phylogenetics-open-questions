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


def width(d, labels):
    return max(d[p] for p in combinations(sorted(labels), 2))


def cherry_optimum(n, displayed, d):
    """Minimize the largest width in the recursive cherry certificate."""
    @cache
    def solve(leaves):
        if len(leaves) == 3:
            return 0, ()
        best = float("inf"), ()
        for x, y in permutations(leaves, 2):
            rest = leaves - {x, y}
            for a, b in combinations(rest, 2):
                q = split(x, y, a, b)
                if q not in displayed:
                    continue
                if not all(split(y, a, b, z) in displayed or split(y, b, a, z) in displayed
                           for z in rest - {a, b}):
                    continue
                old, witness = solve(leaves - {x})
                cost = max(old, width(d, (x, y, a, b)))
                best = min(best, (cost, witness + (q,)))
        return best
    return solve(frozenset(range(n)))


def neighbors(edges):
    table = {}
    for a, b in edges:
        table.setdefault(a, set()).add(b)
        table.setdefault(b, set()).add(a)
    return table


def coherent_optimum(edges, d):
    """Dynamic program on the internal vertices. A state chooses a leaf in each arm."""
    graph = neighbors(edges)
    root = min(graph)

    @cache
    def leaves(x, parent):
        if x >= 0:
            return [x]
        return [z for y in graph[x] - {parent} for z in leaves(y, x)]

    def solve(x, parent):
        near = sorted(graph[x])
        children = {y: solve(y, x) for y in near if y < 0 and y != parent}
        result = []
        for chosen in product(*(leaves(y, x) for y in near)):
            state = dict(zip(near, chosen, strict=True))
            cert, cost = (), 0
            for y, table in children.items():
                pair = [state[z] for z in near if z != y]
                best = float("inf"), ()
                for assignment, subcost, subcert in table:
                    other = [assignment[z] for z in assignment if z != x]
                    if state[y] not in other or assignment[x] not in pair:
                        continue
                    local = width(d, pair + other)
                    best = min(best, (max(local, subcost), subcert + (split(*pair, *other),)))
                cost = max(cost, best[0])
                cert += best[1]
            if cost < float("inf"):
                result.append((state, cost, cert))
        return result

    return min((cost, cert) for _, cost, cert in solve(root, None))


def brute_coherent(edges, d):
    """Independently choose a successor on each oriented internal edge."""
    graph = neighbors(edges)
    pairs = [(a, b) for a, b in edges if a < 0 and b < 0]
    arcs = [(x, y) for a, b in pairs for x, y in ((a, b), (b, a))]
    for choices in product(*(sorted(graph[y] - {x}) for x, y in arcs)):
        successor = dict(zip(arcs, choices, strict=True))

        def leaf(x, y):
            while y < 0:
                x, y = y, successor[x, y]
            return y

        cert = []
        for a, b in pairs:
            first = [leaf(a, x) for x in graph[a] - {b}]
            second = [leaf(b, x) for x in graph[b] - {a}]
            cert.append(split(*first, *second))
        yield max(width(d, x + y) for x, y in cert), tuple(cert)


def check_elimination(n, d, q):
    graph = threshold_edges(d, q)
    # Eliminate in nonincreasing distance to a fixed leaf.
    order = sorted(range(n), key=lambda y: d.get((0, y), 0), reverse=True)
    for i, x in enumerate(order):
        adjacent = [y for y in order[i + 1:] if tuple(sorted((x, y))) in graph]
        assert set(combinations(sorted(adjacent), 2)) <= graph


def check_certificates(n, edges, reference, true, observed, q, depth):
    c, cert = cherry_optimum(n, reference, observed)
    h, coherent = coherent_optimum(edges, observed)
    assert q <= c <= h <= depth + 1
    assert h == min(w for w, _ in brute_coherent(edges, observed))
    for witness in (cert, coherent):
        assert len(witness) == len(set(witness)) == n - 3
        assert closure(n, witness) == reference
        assert max(width(true, a + b) for a, b in witness) <= depth + 2
    check_elimination(n, true, q + 1)


def check_sparse_sharp():
    edges = ((0, -1), (1, -1), (-1, -2), (2, -2), (-2, -3), (3, -3), (4, -3))
    true = tree_distances(5, edges, [1, 3, 3, 1, 3, 1, 3])
    assert known_depth(edges, true) == 10
    observed = {p: (11 if w in (10, 12) else w) for p, w in true.items()}
    q, result = first_complete(5, observed)
    assert q == 11
    check_certificates(5, edges, result, true, observed, q, 10)
    assert any(w == 11 and max(width(true, a + b) for a, b in cert) == 12
               for w, cert in brute_coherent(edges, observed))


def check_sparse_gap():
    edges = ((0, -1), (1, -1), (2, -2), (3, -2), (-1, -3),
             (-2, -3), (4, -4), (-3, -4), (5, -4))
    true = tree_distances(6, edges, [7, 7, 7, 5, 5, 5, 3, 5, 6])
    assert known_depth(edges, true) == 24
    observed = dict(true)
    observed[0, 2] = 25
    observed[1, 2] = 23
    observed[1, 5] = 24
    reference = first_complete(6, true)[1]
    assert max(abs(true[p] - observed[p]) for p in true) == 1
    assert first_complete(6, observed) == (23, reference)
    assert cherry_optimum(6, reference, observed)[0] == 23
    assert coherent_optimum(edges, observed)[0] == 24
    check_certificates(6, edges, reference, true, observed, 23, 24)


def check_exchange(n, edges, true, depth, reference):
    """At a deepest edge exchange two branches, retaining all shorter quartets."""
    graph = neighbors(edges)
    records = quartet_records(n, true)
    short = records_at(records, depth - 1)

    def side(v, p):
        if v >= 0:
            return {v}
        return set.union(*(side(z, v) for z in graph[v] - {p}))

    for u, v in edges:
        if max(u, v) >= 0:
            continue
        a, b = graph[u] - {v}
        x, y = graph[v] - {u}
        arms = (side(a, u), side(b, u), side(x, v), side(y, v))
        if min(width(true, q) for q in product(*arms)) != depth:
            continue
        swapped = [e for e in edges if set(e) not in ({u, a}, {v, x})]
        swapped.extend([(v, a), (u, x)])
        altered = tree_distances(n, swapped, [1] * len(swapped))
        result = records_at(quartet_records(n, altered), n + 1)
        assert short <= result and result != reference
        assert closure(n, short) <= result
        return
    raise AssertionError("No deepest edge")


def capped_bags(n, d, q, size, diameter):
    """Return elimination bags of a feasible completion, or None if none fits."""
    labels = frozenset(range(n))
    neighbors = {x: set() for x in labels}
    for a, b in threshold_edges(d, q):
        neighbors[a].add(b)
        neighbors[b].add(a)

    def bag(gone, x):
        reached = {x}
        todo = [x]
        while todo:
            for y in neighbors[todo.pop()] - reached:
                reached.add(y)
                if y in gone:
                    todo.append(y)
        return frozenset(reached - gone)

    @cache
    def solve(gone):
        if gone == labels:
            return ()
        for x in sorted(labels - gone):
            vertices = bag(gone, x)
            if len(vertices) > size or (len(vertices) > 1 and width(d, vertices) > diameter):
                continue
            rest = solve(gone | {x})
            if rest is not None:
                return (vertices,) + rest
        return None

    result = solve(frozenset())
    solve.cache_clear()
    return result


def choose_bags(n, d, size, diameter):
    """Largest affordable observed cutoff, chosen before quartet inference."""
    levels = sorted(set(d.values()))
    lo, hi, best = -1, len(levels), None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        bags = capped_bags(n, d, levels[mid], size, diameter)
        if bags is None:
            hi = mid
        else:
            lo, best = mid, (levels[mid], bags)
    return best


def pooled_search(n, d, size, diameter):
    plan = choose_bags(n, d, size, diameter)
    if plan is None:
        return None
    cap, bags = plan
    records = [(width(d, taxa), quartet_calls(d, taxa)) for bag in bags
               for taxa in combinations(sorted(bag), 4) if width(d, taxa) <= cap]
    target = len(list(combinations(range(n), 4)))
    for q in sorted({x for x in d.values() if x <= cap}):
        result = closure(n, records_at(records, q))
        keys = {frozenset(p[0] + p[1]) for p in result}
        if len(keys) != len(result):
            return q, None
        if len(result) == target:
            return q, result
    return None


def feasible_by_enumeration(n, d, q, size, diameter):
    """Enumerate allowed supergraphs and inspect every induced subgraph."""
    start = threshold_edges(d, q)
    allowed = threshold_edges(d, diameter)
    if not start <= allowed:
        return False
    options = sorted(allowed - start)
    subsets = [set(s) for k in range(n, 0, -1) for s in combinations(range(n), k)]
    for mask in range(1 << len(options)):
        edges = start | {edge for i, edge in enumerate(options) if mask >> i & 1}

        def clique(vertices):
            return all(pair in edges for pair in combinations(sorted(vertices), 2))

        def simplicial(s, x):
            return clique(y for y in s - {x} if (min(x, y), max(x, y)) in edges)

        if all((len(s) <= size or not clique(s)) and any(simplicial(s, x) for x in s)
               for s in subsets):
            return True
    return False


def check_budget():
    rng = Random(1695)
    for _ in range(12):
        n = 5
        d = {p: rng.randrange(1, 6) for p in combinations(range(n), 2)}
        all_records = quartet_records(n, d)
        for size, diameter in product(range(2, 6), (3, 5)):
            valid = []
            for q in sorted(set(d.values())):
                bags = capped_bags(n, d, q, size, diameter)
                assert (bags is not None) == feasible_by_enumeration(n, d, q, size, diameter)
                if bags is not None:
                    valid.append(q)
                    assert all(len(b) <= size and (len(b) < 2 or width(d, b) <= diameter)
                               for b in bags)
                    local = [(width(d, s), quartet_calls(d, s)) for b in bags
                             for s in combinations(sorted(b), 4)]
                    for w in set(d.values()):
                        if w <= q:
                            assert records_at(local, w) == records_at(all_records, w)
            plan = choose_bags(n, d, size, diameter)
            assert (plan[0] if plan else None) == max(valid, default=None)
            q, result = first_complete(n, d)
            assert pooled_search(n, d, size, diameter) == ((q, result) if q in valid else None)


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
            check_exchange(n, edges, d_true, depth, reference)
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
            size = max(len(s) for k in range(1, n + 1) for s in combinations(range(n), k)
                       if all(pair in oracle for pair in combinations(s, 2)))
            assert pooled_search(n, perturbed, size, q + 2) == (q, reference)
            start = threshold_edges(perturbed, q)
            upper = threshold_edges(perturbed, q + 2)
            assert start <= oracle <= upper
            width_fit = max(perturbed[p] for p in oracle)
            assert q <= width_fit <= q + 2
            assert all(d_true[p] >= q + 2 for p in perturbed if perturbed[p] > width_fit)
            assert upper <= threshold_edges(d_true, depth + 4)
            for shift in (-1, 1):
                shifted = {pair: value + shift for pair, value in d_true.items()}
                assert first_complete(n, shifted) == (depth + shift, reference)
            check_certificates(n, edges, reference, d_true, perturbed, q, depth)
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
    assert result == first_complete(6, true)[1] and q == 35
    assert known_depth(edges, true) == 36
    cycle_pairs = set(combinations([1, 2, 3, 4], 2))
    missing = cycle_pairs - threshold_edges(observed, q)
    assert missing == {(1, 2), (3, 4)}
    assert {observed[pair] for pair in missing} == {q + 2}
    assert {true[pair] for pair in missing} == {36}
    assert max(observed[p] for p in threshold_edges(true, q + 1)) == q + 2
    check_elimination(6, true, q + 1)
    assert choose_bags(6, observed, 5, 37)[0] == q
    assert pooled_search(6, observed, 5, 37) == (q, result)
    assert pooled_search(6, observed, 4, 37) is None
    assert pooled_search(6, observed, 6, 36) is None


if __name__ == "__main__":
    check_budget()
    count = check()
    check_sharp_fill()
    check_sparse_sharp()
    check_sparse_gap()
    print(f"Checked exact cutoff, short-distance noise and chordal witness on {count} trees."
          " Verified budgeted decompositions, sparse certificates, elimination and sharp width examples.")
