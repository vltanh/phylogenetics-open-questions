"""Check the equal-input coupling bound and the quartet separation ingredients."""

from fractions import Fraction as F
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
import json
import math
from random import Random


def tree_pair(m):
    def add_stem(tail):
        for side in reversed(range(4, m + 3)):
            tail = side, tail
        return m + 3, m + 4, tail
    return add_stem(((0, 1), (2, 3))), add_stem(((0, 2), (1, 3)))


def leaf_order(tree):
    if isinstance(tree, int):
        return (tree,)
    return sum((leaf_order(child) for child in tree), ())


def check_bounded_depth():
    checked = 0
    for length in range(1, 65):
        for tree in tree_pair(length):
            graph = defaultdict(set)

            def visit(node, path):
                if isinstance(node, int):
                    return
                for index, child in enumerate(node):
                    target = path + (index,)
                    graph[path].add(target)
                    graph[target].add(path)
                    visit(child, target)

            visit(tree, ())
            for start, neighbors in graph.items():
                if len(neighbors) == 1:
                    continue
                for blocked in neighbors:
                    if len(graph[blocked]) == 1:
                        continue
                    queue = deque([(start, 0)])
                    seen = {blocked, start}
                    while queue:
                        vertex, distance = queue.popleft()
                        if len(graph[vertex]) == 1:
                            assert distance <= 2
                            break
                        new = graph[vertex] - seen
                        seen.update(new)
                        queue.extend((child, distance + 1) for child in new)
                    else:
                        raise AssertionError('internal-edge component has no leaf')
            checked += 1
    return checked


def subtree_pruner(matrix):
    r = len(matrix)

    @lru_cache(None)
    def branch(tree, symbols, parent):
        if isinstance(tree, int):
            return matrix[parent][symbols[0]]
        sections = []
        used = 0
        for child in tree:
            count = len(leaf_order(child))
            sections.append(symbols[used:used + count])
            used += count
        return sum(matrix[parent][state] * math.prod(
            branch(child, section, state)
            for child, section in zip(tree, sections, strict=True)
        ) for state in range(r))

    def pruner(tree, full_pattern):
        return sum(math.prod(branch(child, tuple(full_pattern[i] for i in leaf_order(child)), state)
                             for child in tree) for state in range(r))

    return pruner


def exact_tv_checks():
    results = []
    for m, r in ((1, 4), (2, 4), (4, 2), (6, 2)):
        first, second = tree_pair(m)
        n = m + 5
        e = 2 * n - 3
        for eps in (F(0), F(1, 2 ** m), F(1, 37)):
            theta = F(1, 2)
            pi = (1 - eps,) + (eps / (r - 1),) * (r - 1)
            transition = [[theta * (i == j) + (1 - theta) * pi[j] for j in range(r)] for i in range(r)]
            denominator = math.lcm(*(v.denominator for row in transition for v in row))
            integer_rows = [[int(v * denominator) for v in row] for row in transition]
            evaluate = subtree_pruner(integer_rows)
            first_total, second_total, difference = 0, 0, 0
            for pattern in product(range(r), repeat=n):
                a, b = evaluate(first, pattern), evaluate(second, pattern)
                first_total += a
                second_total += b
                difference += abs(a - b)
            division = r * denominator ** e
            assert first_total == second_total == division
            tv = F(difference, 2 * division)
            bound = (1 - F(1, r)) * theta ** m + (1 + 12 * (1 - theta)) * eps
            assert 0 < tv <= bound
            results.append((m, r, str(eps), float(tv)))
    return results


def quartet_checks():
    comparisons = 0
    rng = Random(200102)
    for _ in range(240):
        m, r = 1, 2
        epsilon = F(rng.randrange(1, 31), 40)
        theta = F(rng.randrange(1, 7), 8)
        pi = (1 - epsilon, epsilon)
        tree, _ = tree_pair(m)
        true_root = (F(1, 4), F(3, 4))
        trans = [[theta * (i == j) + (1 - theta) * pi[j] for j in range(r)] for i in range(r)]
        e = 2 * (m + 5) - 3
        denominator = math.lcm(*(v.denominator for row in trans for v in row))
        integer_rows = [[int(v * denominator) for v in row] for row in trans]
        def joint_branch(node, pattern, parent):
            if isinstance(node, int):
                return integer_rows[parent][pattern[node]]
            return sum(integer_rows[parent][color] * math.prod(
                joint_branch(child, pattern, color) for child in node
            ) for color in range(r))
        full = {}
        for pattern in product(range(r), repeat=m + 5):
            full[pattern] = sum(weight * math.prod(joint_branch(child, pattern, state) for child in tree)
                                for state, weight in enumerate(true_root)) / denominator ** e
        pairs = list(combinations(range(4), 2))
        p = [sum(value for pattern, value in full.items() if pattern[i]) for i in range(4)]
        covariance = {(i, j): sum(v for x, v in full.items() if x[i] and x[j]) - p[i] * p[j]
                      for i, j in pairs}
        same = covariance[0, 1] * covariance[2, 3]
        cross = covariance[0, 2] * covariance[1, 3]
        assert same > 0 and cross > 0
        assert cross == covariance[0, 3] * covariance[1, 2]
        assert same >= cross / theta
        assert min(p) >= epsilon
        comparisons += len(pairs)
    return comparisons


def hellinger_event_checks():
    rng = Random(186195)
    count = 0
    for _ in range(400):
        left = [rng.randrange(0, 1000) for _ in range(8)]
        right = [rng.randrange(0, 1000) for _ in range(8)]
        left = [x / sum(left) for x in left]
        right = [x / sum(right) for x in right]
        square = sum((math.sqrt(p) - math.sqrt(q)) ** 2 for p, q in zip(left, right, strict=True))
        for subset in combinations(range(8), 3):
            p = sum(left[i] for i in subset)
            q = sum(right[i] for i in subset)
            assert abs(p - q) <= 2 * math.sqrt(square * p) + square + 1e-14
            count += 1
    return count


if __name__ == "__main__":
    cases = exact_tv_checks()
    print(json.dumps({
        "exact_total_variation_instances": len(cases),
        "exact_total_variations": cases,
        "literal_bounded_depth_trees": check_bounded_depth(),
        "literal_quartet_covariances_checked": quartet_checks(),
        "hellinger_event_inequality_checks": hellinger_event_checks(),
    }, indent=2, sort_keys=True))
