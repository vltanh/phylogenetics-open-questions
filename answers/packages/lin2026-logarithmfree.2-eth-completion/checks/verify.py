"""Exact checks of the complete score and both normalization steps."""

from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from eth_completion import QuartetCompletion, canonical_pair, monotone_nae, prepare, scaffold_size


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def trim(tree, keep):
    if isinstance(tree, int):
        return tree if tree in keep else None
    return join(trim(tree[0], keep), trim(tree[1], keep))


def replace(tree, leaf, subtree):
    if isinstance(tree, int):
        return subtree if tree == leaf else tree
    return tuple(replace(child, leaf, subtree) for child in tree)


def clusters(tree):
    if isinstance(tree, int):
        yield {tree}
        return
    left, right = (tuple(clusters(child)) for child in tree)
    yield left[0] | right[0]
    yield from left
    yield from right


def caterpillar(labels):
    result = labels[-1]
    for leaf in reversed(labels[:-1]):
        result = leaf, result
    return result


def distances(tree):
    graph = {}

    def visit(node, parent=None):
        vertex = node if isinstance(node, int) else -1 - len(graph)
        graph[vertex] = []
        if parent is not None:
            graph[vertex].append(parent)
            graph[parent].append(vertex)
        if not isinstance(node, int):
            for child in node:
                visit(child, vertex)

    visit(tree)
    outcome = {}
    for i in graph:
        if i < 0:
            continue
        seen = {i: 0}
        queue = [i]
        for vertex in queue:
            for other in graph[vertex]:
                if other not in seen:
                    seen[other] = seen[vertex] + 1
                    queue.append(other)
        outcome[i] = seen
    return outcome


def displayed(dist, q):
    a, b, c, d = q
    comparisons = (dist[a][b] + dist[c][d], dist[a][c] + dist[b][d], dist[a][d] + dist[b][c])
    best = min(comparisons)
    assert comparisons.count(best) == 1
    return a, (b, c, d)[comparisons.index(best)]


def mismatch_by_copy_count(dist, model):
    errors = [0] * 5
    for q in combinations(range(model.size), 4):
        if displayed(dist, q) != model.quartet(q):
            errors[sum(a < model.copies for a in q)] += 1
    return errors


def random_tree(labels, rng):
    pool = list(labels)
    while len(pool) > 1:
        a = pool.pop(rng.randrange(len(pool)))
        b = pool.pop(rng.randrange(len(pool)))
        pool.append((a, b))
    return pool[0]


def normalize_group_tree(tree, group):
    begin = 3 * group
    tokens = set(range(begin, begin + 3))
    keep_all = next(clusters(tree))
    result = []
    for representative in tokens:
        pruned = trim(tree, keep_all - (tokens - {representative}))
        result.append(replace(pruned, representative, ((begin, begin + 1), begin + 2)))
    return result


def scaffold_checks(rng):
    exact_replays = 0
    for v, m, trials in ((3, 6, 12), (4, 9, 12), (4, 36, 1)):
        model = QuartetCompletion(v, {}, m)
        scaffold = list(range(model.copies, model.size))
        block = caterpillar(scaffold)
        for _ in range(trials):
            tree = random_tree(range(model.size), rng)
            dist = distances(tree)
            before = mismatch_by_copy_count(dist, model)
            dominant_outside = 0
            for a, b, c in combinations(range(model.copies), 3):
                if len({a // 3, b // 3, c // 3}) != 3:
                    continue
                sector = Counter(displayed(dist, (a, b, c, y)) for y in scaffold)
                dominant_outside += m - max(sector.values())
            assert m * dominant_outside <= 3 * (model.copies - 2) * before[2]
            if trials == 1:
                representatives = scaffold[:3]
            else:
                representatives = scaffold
            sum_after = 0
            for y in representatives:
                pruned = trim(tree, set(range(model.copies)) | {y})
                fixed = replace(pruned, y, block)
                after = mismatch_by_copy_count(distances(fixed), model)
                assert after[:3] == [0, 0, 0] and after[4] == before[4]
                sum_after += sum(after)
                exact_replays += 1
            if len(representatives) == m:
                assert sum_after <= m * (sum(before) - before[2] + dominant_outside)
    return exact_replays


def copy_checks(rng):
    checked = 0
    for v in (3, 4, 5):
        model = QuartetCompletion(v, {}, 6)
        scaffold = caterpillar(list(range(model.copies, model.size)))
        for trial in range(12):
            copies_tree = random_tree(range(model.copies), rng)
            before_tree = copies_tree, scaffold
            before_dist = distances(before_tree)
            before = mismatch_by_copy_count(before_dist, model)
            a = rng.randrange(v)
            tokens = tuple(range(3 * a, 3 * a + 3))
            near = min((c for c in clusters(copies_tree) if set(tokens) <= c), key=len) - set(tokens)
            outgroup = model.copies
            expected = sum(displayed(before_dist, tuple(sorted((x, y, b, outgroup)))) !=
                           canonical_pair((x, y), (b, outgroup))
                           for x, y in combinations(tokens, 2) for b in range(model.copies)
                           if b not in tokens)
            assert len(near) <= expected
            s, w = len(near), model.copies - 3
            cap = 3 * (comb(s, 2) * (w - s) + comb(s, 3))
            candidates = []
            for fixed in normalize_group_tree(copies_tree, a):
                candidate = mismatch_by_copy_count(distances((fixed, scaffold)), model)
                assert candidate[:3] == [0, 0, 0]
                assert candidate[4] - before[4] <= cap
                candidates.append(candidate)
                checked += 1
            assert sum(row[3] for row in candidates) <= 3 * (before[3] - model.scaffold * expected)
            assert scaffold_size(v) * expected >= cap
    return checked


def rooted_trees(names):
    if len(names) == 1:
        yield next(iter(names))
        return
    first = min(names)
    rest = sorted(names - {first})
    for count in range(len(rest)):
        for others in combinations(rest, count):
            left = {first, *others}
            for a in rooted_trees(left):
                for b in rooted_trees(names - left):
                    yield a, b


def normalized_scores():
    yes = prepare(["a", "b", "c", "d"], [["a", "b", "c", "d"]])
    no = QuartetCompletion(5, {(0, 1, 2, 3): (0, 1), (0, 1, 2, 4): (0, 1),
                                (0, 1, 3, 4): (0, 3), (0, 2, 3, 4): (0, 2),
                                (1, 2, 3, 4): (1, 3)}, 6)
    result = []
    for model in (yes, no):
        scores = []
        scaffold = caterpillar(list(range(model.copies, model.size)))
        for tail in rooted_trees(set(range(1, model.taxa))):
            source = 0, tail
            dist = distances(source)
            misses = sum(displayed(dist, q) != split for q, split in model.given.items())
            def expand(t):
                if isinstance(t, int):
                    a = 3 * t
                    return ((a, a + 1), a + 2)
                return tuple(expand(child) for child in t)
            error = sum(mismatch_by_copy_count(distances((expand(source), scaffold)), model))
            assert error == model.budget + 81 * misses
            scores.append(error)
        result.append({"source_taxa": model.taxa, "trees": len(scores), "budget": model.budget,
                       "min_normalized_score": min(scores)})
    assert result[0]["min_normalized_score"] == result[0]["budget"]
    assert result[1]["min_normalized_score"] > result[1]["budget"]
    return result


def basic_logic():
    fano = tuple(q for q in combinations(range(1, 8), 3) if q[0] ^ q[1] ^ q[2] == 0)
    count = 0
    for colors in product(range(2), repeat=7):
        acceptable = tuple(q for q in fano if len({colors[i - 1] for i in q}) > 1)
        assert len(acceptable) < len(fano)
        if len(acceptable) == len(fano) - 1 and (1, 2, 3) not in acceptable:
            assert colors[0] == colors[1] == colors[2]
            count += 1
    assert count == 10
    for a, b, c, d in product(range(2), repeat=4):
        assert (len({a, b, c, d}) > 1) == any(len({a, b, u}) > 1 and len({1 - u, c, d}) > 1
                                                   for u in (0, 1))
    v, triples = monotone_nae([[1, -2, 3], [-1, 2, 4]])
    assert v == 56 and len(triples) == 53

    for v in range(1, 150):
        m = scaffold_size(v)
        assert m % 3 == 0 and m > 3 * (3 * v - 2)
        w = 3 * (v - 1)
        assert all(m * s > 3 * (comb(s, 2) * (w - s) + comb(s, 3)) for s in range(1, w + 1))
    return count


if __name__ == "__main__":
    rng = Random(72382)
    print(json.dumps({"scaffold_replays": scaffold_checks(rng), "copy_repairs": copy_checks(rng),
                      "full_normalized_tree_checks": normalized_scores(), "fano_witnesses": basic_logic()},
                     indent=2, sort_keys=True))
