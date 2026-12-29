"""Independent graph restrictions, exhaustive median checks and reduction checks."""
from itertools import combinations, permutations, product
from collections import defaultdict
from math import comb
import json
import random
from pathlib import Path
from check_level_one import verify as verify_level_one
from consensus import distance, solve, solve_rows, kendall, anchor_score, unfold, amplification


def make_graph(order, sizes, hybrid_size):
    """Two arrows enter H in the cycle (H, *order)."""
    graph = defaultdict(set)
    leaves = {}
    ports = ("H",) + tuple(order)
    counter = 0

    def edge(a, b):
        graph[a].add(b)
        graph[b].add(a)

    def attach(parent, labels):
        nonlocal counter
        if len(labels) == 1:
            v = ("leaf", labels[0])
            edge(parent, v)
            leaves[v] = labels[0]
        else:
            counter += 1
            v = ("pendant", counter)
            edge(parent, v)
            attach(v, labels[:1])
            attach(v, labels[1:])

    for a, b in zip(ports, ports[1:] + ports[:1]):
        edge(("cycle", a), ("cycle", b))
    for p in ports:
        k = hybrid_size if p == "H" else sizes[p]
        attach(("cycle", p), [(p, j) for j in range(k)])
    directed = {(("cycle", order[0]), ("cycle", "H")),
                (("cycle", order[-1]), ("cycle", "H"))}
    return graph, leaves, directed


def graph_quarnet(order, sizes, hybrid_size, selected):
    """Apply actual gall pruning, 2-hybrid deletion, triangle contraction.

    The surviving cycle has one vertex per represented port. With <=3
    represented ports it contracts completely. Without H its 2-reticulation
    is deleted. No assumed score formula is used by this graph evaluator.
    """
    graph, leaves, directed = make_graph(order, sizes, hybrid_size)
    selected = frozenset(selected)
    chosen_ports = {x[0] for x in selected}

    def delete(v):
        for u in list(graph.get(v, ())):
            graph[u].discard(v)
        graph.pop(v, None)

    for v, label in list(leaves.items()):
        if label not in selected:
            delete(v)
            del leaves[v]
    # A non-selected pendant tree disappears by deleting its unlabeled tips.
    changed = True
    while changed:
        changed = False
        for v in list(graph):
            if v[0] == "pendant" and len(graph[v]) <= 1:
                delete(v)
                changed = True
    if "H" not in chosen_ports:
        delete(("cycle", "H"))
    elif len(chosen_ports) <= 3:
        # Suppressing unrepresented degree-2 cycle ports leaves a 2- or
        # 3-cycle; parallel-edge / triangle suppression contracts it.
        center = ("contracted", 0)
        cycle = {v for v in graph if v[0] == "cycle"}
        outside = {u for v in cycle for u in graph[v] if u not in cycle}
        for v in cycle:
            delete(v)
        for u in outside:
            graph[center].add(u)
            graph[u].add(center)
    changed = True
    while changed:
        changed = False
        for v in list(graph):
            if v in leaves:
                continue
            if len(graph[v]) <= 1:
                delete(v)
                changed = True
            elif len(graph[v]) == 2:
                a, b = tuple(graph[v])
                delete(v)
                graph[a].add(b)
                graph[b].add(a)
                changed = True
    # A remaining 4-cycle has each leaf attached directly. Read the cycle
    # both ways starting at its (retained) unique reticulation.
    cyc = [v for v in graph if v not in leaves]
    cycle_edges = sum(u in cyc for v in cyc for u in graph[v]) // 2
    if len(cyc) == 4 and cycle_edges == 4:
        root = ("cycle", "H")
        assert root in graph
        words = []
        for nxt in sorted((u for u in graph[root] if u in cyc), key=repr):
            sequence = [root, nxt]
            while len(sequence) < 4:
                sequence.append(next(u for u in graph[sequence[-1]]
                                     if u in cyc and u != sequence[-2]))
            words.append(tuple(next(leaves[u] for u in graph[v] if u in leaves)
                               for v in sequence))
        return ("cycle", min(words, key=repr))
    # Extract the unique 2|2 split from the remaining quartet tree.
    assert sum(len(ns) for ns in graph.values()) // 2 == len(graph) - 1
    splits = set()
    for v in graph:
        for w in graph[v]:
            seen, stack = {v}, [v]
            while stack:
                x = stack.pop()
                for y in graph[x]:
                    if {x, y} == {v, w} or y in seen:
                        continue
                    seen.add(y)
                    stack.append(y)
            side = frozenset(leaves[x] for x in seen if x in leaves)
            if len(side) == 2:
                splits.add(frozenset((side, selected - side)))
    assert len(splits) == 1
    return ("tree", next(iter(splits)))


def main():
    rng = random.Random(20261129)
    if not __debug__:
        raise RuntimeError('Run without optimization to execute the assertions')
    stats = verify_level_one()
    ports = tuple("abcde")
    rows = [("abc", 9), ("acb", 8), ("abc", 1), ("dcb", 2),
            ("abcd", 12), ("dcba", 1), ("acbd", 10), ("debc", 5), ("adec", 0)]

    def direct(order):
        score = 7
        for word, weight in rows:
            retained = [x for x in order if x in word]
            if len(word) == 3:
                agrees = retained[1] == word[1]
            else:
                agrees = set(retained[:2]) in (set(word[:2]), set(word[2:]))
            if not agrees:
                score += weight
        return score

    answer = solve_rows(ports, iter(rows), 7)
    assert direct(answer["order"]) == answer["score"] == min(map(direct, permutations(ports)))
    assert solve_rows(ports, [], 3)["score"] == 3
    for bad in [[("aac", 1)], [("abf", 1)], [("abc", -1)], [("abc", True)], [("ab", 1)]]:
        try:
            solve_rows(ports, bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    stats["weighted_rows_optimum"] = answer["score"]
    comparisons = 0
    restrictions = 0
    for n, h, size in [(3, 1, 1), (4, 1, 1), (3, 2, 2), (4, 2, 1)]:
        labels = tuple(f"v{i}" for i in range(n))
        sizes = {x: size for x in labels}
        taxa = [("H", i) for i in range(h)] + [(x, i) for x in labels for i in range(size)]
        qs = tuple(combinations(taxa, 4))
        orders = list(permutations(labels))
        signatures = {}
        for order in orders:
            signatures[order] = [graph_quarnet(order, sizes, h, q) for q in qs]
            restrictions += len(qs)
        for a, b in combinations(orders, 2):
            literal = sum(x != y for x, y in zip(signatures[a], signatures[b]))
            assert literal == distance(a, b, sizes, h), (a, b, literal)
            comparisons += 1
    stats.update(literal_graph_restrictions=restrictions, graph_pair_distances=comparisons)

    median_cases = 0
    for n in range(3, 8):
        labels = tuple(range(n))
        all_orders = list(permutations(labels))
        for _ in range(4 if n < 7 else 2):
            profile = [rng.choice(all_orders) for _ in range(4)]
            sizes = {x: rng.randrange(1, 4) for x in labels}
            h = rng.randrange(1, 4)
            answer = solve(profile, sizes, h)
            expected = min(sum(distance(p, r, sizes, h) for r in profile) for p in all_orders)
            assert answer["score"] == expected
            assert answer["states"] == 2 ** n
            median_cases += 1
    stats["exhaustive_median_instances"] = median_cases

    repair_cases = 0
    reduction_instances = 0
    for m in range(2, 6):
        variables = tuple(range(1, m + 1))
        rankings = list(permutations(variables))
        all_galls = list(permutations((0,) + variables))
        k, cap = amplification(m, 4)
        sizes = {0: k, **{x: 1 for x in variables}}
        for _ in range(2):
            profile = [rng.choice(rankings) for _ in range(4)]
            best_kemeny = min(sum(kendall(p, r) for r in profile) for p in rankings)
            best_gall = None
            for order in all_galls:
                anchor = anchor_score(order, profile, 0)
                repaired = sum(kendall(unfold(order, 0), r) for r in profile)
                assert repaired <= anchor
                full = sum(distance(order, (0,) + tuple(r), sizes, k) for r in profile)
                residual = full - k * k * anchor
                assert 0 <= residual <= cap < k * k
                best_gall = full if best_gall is None else min(best_gall, full)
                repair_cases += 1
            assert best_gall // (k * k) == best_kemeny
            reduction_instances += 1
    stats.update(anchor_repair_cases=repair_cases, full_reduction_instances=reduction_instances)
    for m in range(2, 100):
        amplification(m)
    print(json.dumps(stats, indent=2))
    Path(__file__).with_name("verification-results.json").write_text(json.dumps(stats, indent=2) + "\n")


if __name__ == "__main__":
    main()
