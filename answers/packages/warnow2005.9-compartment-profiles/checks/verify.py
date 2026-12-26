"""Check fixed-topology profiles, the exact box criterion, and the binary examples."""

import json
import math
from itertools import combinations, product
from random import Random

from experiment import search, verify_overlap


def metric_message(costs, distance):
    return tuple(min(value + distance(parent, state) for state, value in enumerate(costs))
                 for parent in range(len(costs)))


def verify_metric():
    checked = 0
    for placement in ((0, 1, 2), (0, 2, 5), (0, 4, 7)):
        def distance(first, second):
            return abs(placement[first] - placement[second])

        for costs in product(range(9), repeat=3):
            minimum = min(costs)
            roots = [state for state, cost in enumerate(costs) if cost == minimum]
            from_roots = tuple(min(distance(parent, state) for state in roots)
                               for parent in range(len(costs)))
            message = metric_message(costs, distance)
            rhs = all(cost - minimum >= closest for cost, closest in zip(costs, from_roots, strict=True))
            assert (message == tuple(minimum + closest for closest in from_roots)) == rhs
            for parent, alternative in product(range(len(costs)), repeat=2):
                assert abs(message[parent] - message[alternative]) <= distance(parent, alternative)
            checked += 1
    return checked


def conditional(tree, column):
    if isinstance(tree, int):
        return tuple(0 if state == column[tree] else math.inf for state in range(2))
    left, right = (message(child, column) for child in tree)
    return tuple(first + second for first, second in zip(left, right, strict=True))


def message(tree, column):
    return metric_message(conditional(tree, column), lambda first, second: int(first != second))


def brute_score(tree, column):
    edges = []
    leaves = {}
    vertex_count = 0

    def visit(node):
        nonlocal vertex_count
        vertex = vertex_count
        vertex_count += 1
        if isinstance(node, int):
            leaves[vertex] = column[node]
        else:
            for child in node:
                edges.append((vertex, visit(child)))
        return vertex

    visit(tree)
    interior = sorted(set(range(vertex_count)) - leaves.keys())
    best = math.inf
    for states in product(range(2), repeat=len(interior)):
        labels = leaves | dict(zip(interior, states, strict=True))
        best = min(best, sum(labels[first] != labels[second] for first, second in edges))
    return best


def verify_reversal():
    inner = (0, 1)
    trees = (
        ((inner, 2), (3, 4)),
        ((inner, 3), (2, 4)),
        ((inner, 4), (2, 3)),
    )
    proxy_trees = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    checked = 0
    for tie_choices in product(range(2), repeat=2):
        full = tuple((0, 1, chosen, 1 - chosen, 1 - chosen) for chosen in tie_choices)
        full += ((1, 1, 0, 1, 0),)
        proxy = tuple((chosen, chosen, 1 - chosen, 1 - chosen) for chosen in tie_choices)
        proxy += ((1, 0, 1, 0),)
        exact = [sum(brute_score(t, column) for column in full) for t in trees]
        singleton = [sum(brute_score(t, column) for column in proxy) for t in proxy_trees]
        assert exact == [6, 5, 6]
        assert singleton == [4, 5, 6]
        for tree, matrix in [(t, full) for t in trees] + [(t, proxy) for t in proxy_trees]:
            for column in matrix:
                assert brute_score(tree, column) == min(conditional(tree, column))
                checked += 1
    return checked


def verify_boxes():
    alphabet = frozenset(range(3))
    assignments = list(product(alphabet, repeat=2))
    subsets = [frozenset(values) for size in range(1, 4) for values in combinations(alphabet, size)]
    pairs = list(product(subsets, repeat=2))

    def test(profiles):
        minimum = min(offset for offset, _ in profiles)
        allowed = tuple(frozenset.union(*(roots[site] for offset, roots in profiles if offset == minimum))
                        for site in range(2))
        boxes = []
        inequalities = True
        for offset, sets in profiles:
            extra = [roots - allowed_at_site for roots, allowed_at_site in zip(sets, allowed, strict=True)]
            gap = offset - minimum - sum(bool(values) for values in extra)
            inequalities &= gap >= 0
            if gap == 0:
                boxes.append(tuple(additional or (roots | (alphabet - allowed_at_site))
                                   for additional, roots, allowed_at_site in zip(extra, sets, allowed, strict=True)))
        predicted = inequalities and all(any(all(p in options for p, options in zip(x, box, strict=True))
                                            for box in boxes) for x in assignments)
        exact = all(min(offset + sum(p not in roots for p, roots in zip(x, sets, strict=True))
                        for offset, sets in profiles)
                    == minimum + sum(p not in roots for p, roots in zip(x, allowed, strict=True))
                    for x in assignments)
        assert predicted == exact

    checked = 0
    for first, second, difference in product(pairs, pairs, range(4)):
        test([(0, first), (difference, second)])
        checked += 1
    rng = Random(200509)
    for _ in range(500):
        test([(rng.randrange(5), rng.choice(pairs)) for _ in range(4)])
        checked += 1
    return checked


def rooted_triple(taxa, choice):
    return (tuple(taxon for index, taxon in enumerate(taxa) if index != choice), taxa[choice])


def fold_blocks(blocks):
    if len(blocks) == 1:
        return blocks[0]
    return blocks[0], fold_blocks(blocks[1:])


def verify_free():
    topologies = [rooted_triple((0, 1, 2), choice) for choice in range(3)]
    columns = ((0, 0, 1), (0, 1, 0))
    messages = [[message(t, column) for column in columns] for t in topologies]
    values = [min(sum(row[site][state] for site, state in enumerate(x)) for row in messages)
              for x in product(range(2), repeat=2)]
    assert values == [2, 2, 2, 3]
    for length in range(1, 9):
        best = length * message(topologies[2], columns[0])[1]
        alternative = length * message(topologies[1], columns[0])[1]
        assert alternative - best == length
    return len(values)


def verify_lists():
    checked = 0
    for count in range(1, 6):
        choices = list(product(range(3), repeat=count))
        columns = []
        for active in range(count):
            for private in range(3):
                columns.append(tuple(
                    int(cherry == private) if block == active else mate
                    for block, cherry, mate in product(range(count), range(3), range(2))
                ))

        def tree_from(association):
            blocks = [rooted_triple(tuple((6 * b + 2 * c, 6 * b + 2 * c + 1) for c in range(3)), choice)
                      for b, choice in enumerate(association)]
            return fold_blocks(blocks)

        profiles = {key: [message(tree_from(key), column) for column in columns] for key in choices}
        for desired in choices:
            x = tuple(int(private == digit) for digit in desired for private in range(3))
            costs = {key: sum(row[state] for row, state in zip(rows, x, strict=True))
                     for key, rows in profiles.items()}
            expected = 3 * count * (3 * (count - 1) + 1)
            assert all(costs[key] == expected + sum(a != b for a, b in zip(key, desired, strict=True))
                       for key in choices)
            if count <= 3:
                anchor = (6 * count, 6 * count + 1)
                full_tree = (tree_from(desired), anchor)
                exact_with_exterior = sum(min(conditional(full_tree, column + (state, state)))
                                          for column, state in zip(columns, x, strict=True))
                assert exact_with_exterior == expected
            checked += len(choices)
    return checked


def verify_envelopes():
    checked = 0
    for k in range(1, 4):
        associations = list(product(range(3), repeat=k))
        words = list(product(range(2), repeat=3*k))
        floor = 3*k*(3*(k-1)+1)
        table = {}
        for x in words:
            costs = [floor + sum(bit for j, bit in enumerate(x) if j % 3 != t[j//3])
                     for t in associations]
            excess = sum(max(0, sum(x[i:i+3])-1) for i in range(0, len(x), 3))
            table[x] = min(costs)
            assert table[x] == floor + excess
            assert abs(3*table[x] - (3*floor-k+2*sum(x))) <= k
        assert max(abs(3*score-(3*floor-k+2*sum(x))) for x, score in table.items()) == k

        def indicator(t):
            return tuple(int(t[i] == j) for i in range(k) for j in range(3))

        for a in associations:
            weighted = 0
            for b in associations:
                xy = list(zip(indicator(a), indicator(b), strict=True))
                d = sum(i != j for i, j in zip(a, b, strict=True))
                joined = tuple(x | y for x, y in xy)
                common = tuple(x & y for x, y in xy)
                assert table[joined] == floor + d and table[common] == floor
                weighted += 4**(k-d)
            assert weighted == 6**k
        for x, y in product(words, repeat=2):
            changes = sum(i != j for i, j in zip(x, y, strict=True))
            assert table[x] <= table[y] + changes
            checked += 1
    return checked


def verify_search():
    verify_overlap()
    # Pack every column on eight taxa into one collection of Fitch masks.
    columns = list(product(range(2), repeat=8))
    packed = [sum(c[i] << j for j, c in enumerate(columns)) for i in range(8)]
    rows = [packed[i:i+2] for i in range(0, 8, 2)]
    full, _, bags, _, _, _ = search(rows, len(columns))
    topologies = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    checked = 0
    for bag in [None, 0, 1, 2, 3]:
        roots = [(2*i, 2*i+1) if bag in (None, i) else 2*i for i in range(4)]
        for t, (i, j, k, l) in enumerate(topologies):
            tree = ((roots[i], roots[j]), (roots[k], roots[l]))
            expected = sum(min(conditional(tree, col)) for col in columns)
            assert expected == (full if bag is None else bags[bag])[t]
            checked += len(columns)
    return checked


def verify_backbone():
    from fractions import Fraction
    from backbone import (Fitch, SPLITS, TREES, evaluate, graft, group, infer,
                          scores, simulate)
    from itertools import combinations

    rows, _ = simulate(24, 3, 6027, "random")
    groups, refs, sizes = group(rows)
    # Direct averages over leaf pairs give an independent clustering check.
    clusters = {i: ([i], i) for i in range(len(rows))}
    for k in range(len(rows), 2*len(rows)-8):
        def mean(pair):
            a, b = (clusters[i][0] for i in pair)
            return Fraction(sum((rows[x] ^ rows[y]).bit_count() for x in a for y in b),
                            len(a) * len(b))
        i, j = min(combinations(clusters, 2), key=lambda p: (mean(p), p))
        a, left = clusters.pop(i)
        b, right = clusters.pop(j)
        clusters[k] = (a+b, (left, right))
    assert [(min(a), len(a), t) for a, t in sorted(clusters.values(), key=lambda z: min(z[0]))] == list(
        zip(refs, sizes, groups, strict=True))
    model = Fitch(3)
    tips = [model.tip(x) for x in rows]
    roots = [evaluate(g, tips, model.join) for g in groups]
    costs = scores(roots, model)
    # Independent Sankoff recurrences on expanded trees for every candidate.
    columns = [[(x >> j) & 1 for x in rows] for j in range(3)]
    for t, score in zip(TREES, costs, strict=True):
        expanded = graft(t, groups)
        assert sum(min(conditional(expanded, col)) for col in columns) == score
    record, trees, _ = infer(rows, 3)
    assert record["optimum"] == min(costs)
    common = set().union(*SPLITS)
    for i in range(8):
        reps = refs.copy()
        reps[i] = groups[i]
        # A subsample of local scores also checks expansion on the shared tips.
        local = scores([roots[j] if j == i else tips[r] for j, r in enumerate(refs)], model)
        for j in range(0, len(TREES), 97):
            tree = graft(TREES[j], reps)
            assert sum(min(conditional(tree, col)) for col in columns) == local[j]
        best = min(local)
        for j, value in enumerate(local):
            if value == best:
                common.intersection_update(SPLITS[j])
    assert len(common) == record["retained"]
    picked = min((i for i, s in enumerate(SPLITS) if common <= s), key=costs.__getitem__)
    assert graft(TREES[picked], groups) == trees["overlap"]
    return len(TREES)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification.")
    print(json.dumps({
        "binary_exterior_pairs": verify_envelopes(),
        "expanded_backbones": verify_backbone(),
        "reference_searches": verify_search(),
        "metric_vectors": verify_metric(),
        "five_taxon_exhaustive_column_scores": verify_reversal(),
        "arbitrary_box_profiles": verify_boxes(),
        "two_site_exterior_states": verify_free(),
        "fully_observed_topology_context_pairs": verify_lists(),
    }, indent=2, sort_keys=True))
