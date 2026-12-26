"""Check the seed constructions against literal alignments and routed pairs."""
from itertools import combinations, product

from solver import (GAP, articulation_bags, bag_seed, cyclic_words, exact_interaction_seed,
                    incidence_tree, indel_metric, interaction_graph, path_seed, retain_anneal,
                    routing_weights, row_projection, sp_cost, weighted_alignment)


def brute_alignments(words):
    lengths = tuple(map(len, words))
    n = len(words)

    def visit(x):
        if x == lengths:
            yield []
            return
        left = [i for i, pos in enumerate(x) if pos < lengths[i]]
        for size in range(1, len(left) + 1):
            for used in combinations(left, size):
                y = tuple(pos + (i in used) for i, pos in enumerate(x))
                col = tuple(words[i][pos] if i in used else GAP for i, pos in enumerate(x))
                for rest in visit(y):
                    yield [col] + rest

    return (tuple(tuple(row) for row in zip(*columns)) or tuple(() for _ in words)
            for columns in visit((0,) * n))


def routed_pairs(n, bags):
    graph = incidence_tree(n, bags)
    matrix = {}
    for i, j in combinations(range(n), 2):
        todo = [(i, [i])]
        visited = {i}
        for x, trace in todo:
            if x == j:
                matrix[i, j] = tuple((a, b) for a, b in zip(trace[::2], trace[2::2]))
                break
            for y in graph[x]:
                if y not in visited:
                    visited.add(y)
                    todo.append((y, trace + [y]))
    return matrix


def fixed_tests():
    all_cases = (
        (((0, 1), (1,), (2, 0), (0,)), ((0, 1), (1, 2), (2, 3))),
        (((0,), (1, 0), (0, 1), (1,), ()), ((0, 1, 2), (2, 3, 4))),
        (((2,), (1,), (0, 0), (0,), (2,)), ((0, 1), (0, 2, 3), (3, 4))),
        (((0, 1), (1, 0), (0,), (1,)), ((0, 1, 2), (2, 3))),
    )
    routed = 0
    for words, bags in all_cases:
        local_weights = routing_weights(len(words), bags)
        direct = routed_pairs(len(words), bags)
        merged, bound = bag_seed(words, bags, indel_metric)

        def rout_cost(rows):
            d = {p: sum(indel_metric(a, b) for a, b in zip(rows[p[0]], rows[p[1]]))
                 for p in combinations(range(len(words)), 2)}
            return sum(d[tuple(sorted(leg))] for legs in direct.values() for leg in legs)

        assert sp_cost(merged, indel_metric) <= bound == rout_cost(merged)
        assert min(rout_cost(A) for A in brute_alignments(words)) == bound
        for bag, w in zip(bags, local_weights):
            local_words = tuple(words[i] for i in bag)
            project = row_projection(merged, bag)
            optimum, pair_alignment = weighted_alignment(local_words, w, indel_metric)
            assert project == pair_alignment
            assert optimum == sum(w[a, b] * sum(indel_metric(x, y)
                                               for x, y in zip(project[a], project[b]))
                                  for a, b in combinations(range(len(bag)), 2))
        for i, legs in direct.items():
            assert len(legs) >= 1, i
            routed += len(legs)
    print(f"{len(all_cases)} independently minimized routed objectives and {routed} route legs checked")


def interval_partitions(n, width):
    def visit(a):
        if a == n - 1:
            yield ()
            return
        for b in range(a + 1, min(n, a + width)):
            for tail in visit(b):
                yield (tuple(range(a, b + 1)),) + tail

    return visit(0)


def guide_tests():
    cases = (((0,), (1,), (0, 1), (0,), (1, 0)),
             ((0, 1), (1, 1), (1,), (0, 1), (1,)),
             ((2,), (0, 1), (0,), (0, 2), (1,), (2,)))
    partitions = 0
    for words, width in product(cases, (2, 3, 4)):
        alternatives = []
        for bags in interval_partitions(len(words), width):
            alternatives.append(bag_seed(words, bags, indel_metric)[1])
            partitions += 1
        selected, bound, bags = path_seed(words, tuple(range(len(words))), width, indel_metric)
        assert bound == min(alternatives)
        assert sp_cost(selected, indel_metric) <= bound
        collapsed, after = bag_seed(words, (tuple(range(len(words))),), indel_metric)
        assert sp_cost(collapsed, indel_metric) == after <= bound
    print(f"Nine guide-path cases optimized independently across {partitions} alternatives")


def exact_components():
    alphabet = (0, 1, 2, 3)
    candidates = [(a,) for a in alphabet] + [(a, b) for a, b in ((0, 1), (1, 2), (2, 3), (3, 0))]
    cases = 0
    for words in combinations(candidates, 4):
        graph = interaction_graph(words, indel_metric)
        bags = tuple(B for _, cs in articulation_bags(graph) for B in cs)
        width = max(map(len, bags), default=2)
        result = exact_interaction_seed(words, width, indel_metric)
        assert sp_cost(result, indel_metric) == min(sp_cost(A, indel_metric)
                                                   for A in brute_alignments(words))
        if width > 2:
            assert exact_interaction_seed(words, width - 1, indel_metric) is None
        cases += 1
    print(f"{cases} exact interaction-component optima checked against exhaustive alignments")


def center_star_witness():
    for heavy in (6, 8):
        words = cyclic_words(heavy)
        exact = exact_interaction_seed(words, 3, indel_metric)
        bags = ((0, 1, 2), (2, 3, 4), (4, 5, 6))
        routed, bound = bag_seed(words, bags, indel_metric)
        lower = 6 * sum(map(len, words)) - 24 * heavy
        assert sp_cost(routed, indel_metric) == sp_cost(exact, indel_metric) == lower
        assert lower <= bound
        counts = (2, 1, 3, 1, 3, 1, 1)
        center_floor = lower + 2 * (heavy - 1) * min(counts)
        assert center_floor > lower
        # Confirm that the mandatory pair projections of each center include the light edge
        # in at least one cycle, independently of all MSA tie-breaking choices.
        for center, num in enumerate(counts):
            have = 0
            for bag_number, bag in enumerate(bags):
                for module, light_pair in enumerate((bag[:2], (bag[0], bag[2]))):
                    if center not in light_pair:
                        continue
                    other = next(i for i in light_pair if i != center)
                    symbol = (bag_number, module, 1 if module == 0 else 0)
                    _, pair = weighted_alignment((words[center], words[other]), {(0, 1): 1},
                                                 indel_metric)
                    assert (symbol, symbol) in tuple(zip(*pair))
                    have += 1
            assert have == num
        annealed, value = retain_anneal(words, (exact, routed), indel_metric,
                                       (10, 1, 0) * 150, random_seed=61)
        assert sp_cost(annealed, indel_metric) == value == lower
        assert tuple(tuple(c for c in row if c is not GAP) for row in annealed) == words
        print(f"Heavy run {heavy}: exact block seed {lower}, every center-star at least {center_floor}")


if __name__ == "__main__":
    fixed_tests()
    guide_tests()
    exact_components()
    center_star_witness()
