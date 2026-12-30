"""Cross-check exact merge scores, color streaming, and the complete solver."""

from itertools import combinations, product
from math import inf
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from polyspace_mqi import (balanced_clusters, build_restriction, color_partitions, encode_quartets,
                           join, leaves, merge, restrict, rooted_trees, solve, tree_charge)


def independent_cluster_masks(tree):
    if isinstance(tree, int):
        return (1 << tree,)
    left = independent_cluster_masks(tree[0])
    right = independent_cluster_masks(tree[1])
    return (left[0] | right[0], *left, *right)


def quartet(tree, taxa):
    candidates = {min(q, taxa ^ q) for mask in independent_cluster_masks(tree)
                  if (q := mask & taxa).bit_count() == 2}
    assert len(candidates) == 1, (tree, taxa, candidates)
    return next(iter(candidates))


def table_for(tree, n):
    output = {}
    for row in combinations(range(n), 4):
        q = sum(1 << leaf for leaf in row)
        output[q] = quartet(tree, q)
    return output


def random_table(n, rng):
    output = {}
    for row in combinations(range(n), 4):
        a, b, c, d = (1 << leaf for leaf in row)
        values = [min(a | b, c | d), min(a | c, b | d), min(a | d, b | c)]
        output[a | b | c | d] = rng.choice(values)
    return output


def taxon_tree(mask):
    return next(rooted_trees(i for i in range(mask.bit_length()) if mask & (1 << i)))


def expand(tree, atoms):
    if isinstance(tree, int):
        return taxon_tree(atoms[tree])
    return expand(tree[0], atoms), expand(tree[1], atoms)


def direct_partial_score(tree, atoms, table, n):
    whole = sum(atoms.values())
    internal = expand(tree, atoms)
    outside = ((1 << n) - 1) ^ whole
    full = (internal, taxon_tree(outside)) if outside else internal
    active = {q: value for q, value in table.items()
              if (q & whole).bit_count() >= 3 and all((q & atom).bit_count() < 3
                                                       for atom in atoms.values())}
    return sum(quartet(full, q) != exp for q, exp in active.items())


def check_merges(rng):
    comparisons = 0
    peak = {"calls": 0, "max_depth": 0, "separators": 0}
    for m in range(2, 8):
        available = tuple(rooted_trees(range(m)))
        tree_limit = 5 if m >= 7 else 17
        for _ in range(tree_limit):
            root = rng.choice(available)
            constraints = []
            shuffled = rng.sample(range(m), m)
            for i in range(0, m, 2):
                subset = frozenset(shuffled[i:i + 3])
                constraints.append(restrict(root, subset))
            half = frozenset(shuffled[:(m + 1) // 2])
            constraints.append(restrict(root, half))
            if len(half) >= 3 and rng.randrange(2):
                constraints.append(rng.choice(tuple(rooted_trees(half))))
            all_masks = {}
            n = m + 4
            for i in range(m):
                all_masks[i] = 1 << i
            for i in range(m, m + 2):
                place = rng.randrange(m)
                all_masks[place] |= 1 << i
            table = random_table(n, rng)
            feasible = [tree for tree in available
                        if all(restrict(tree, leaves(u)) == u for u in constraints)]
            expected = min((direct_partial_score(t, all_masks, table, n) for t in feasible), default=inf)
            stats = dict.fromkeys(peak, 0)
            value, witness = merge(all_masks, constraints, table, stats)
            assert value == expected
            assert witness in feasible if feasible else witness is None
            if witness is not None:
                assert direct_partial_score(witness, all_masks, table, n) == value
            for key in peak:
                peak[key] = max(peak[key], stats[key])
            if m >= 4 and feasible:
                clusters = set(balanced_clusters(frozenset(all_masks), constraints))
                for tree in feasible:
                    valid = {c for c in tree_clusters(tree)
                             if (m + 2) // 3 <= len(c) <= 2 * m // 3}
                    assert valid and valid <= clusters
            comparisons += 1
    return comparisons, peak


def tree_clusters(t):
    yield leaves(t)
    if not isinstance(t, int):
        for child in t:
            yield from tree_clusters(child)


def exhaustive_five_taxon_merges():
    leaves_left = frozenset(range(1, 5))
    reference = list(rooted_trees(leaves_left))
    scopes = []
    for a, b, c, d in combinations((1 << bit for bit in range(5)), 4):
        scopes.append((a | b | c | d, (min(a | b, c | d), min(a | c, b | d), min(a | d, b | c))))
    labels = {x: 1 << x for x in leaves_left}
    fixed = [{q: quartet((0, tree), q) for q, _ in scopes} for tree in reference]
    decisions = 0
    for choices in product(range(3), repeat=len(scopes)):
        table = {q: candidates[i] for (q, candidates), i in zip(scopes, choices)}
        best, witness = merge(labels, tuple(sorted(leaves_left)), table)
        assert best == min(sum(table[q] != p for q, p in row.items()) for row in fixed)
        assert sum(quartet((0, witness), q) != split for q, split in table.items()) == best
        decisions += 1
    return decisions


def check_repair_witness():
    example = json.loads((ROOT / "examples/five-taxa.json").read_text())
    labels, quartets, k = encode_quartets(example)
    assert all(build_restriction(tuple(i for i in range(len(labels)) if i != a), a, quartets) is None
               for a in range(len(labels)))
    value, tree, anchor, stats = solve(len(labels), quartets, k)
    assert value == sum(quartet((anchor, tree), q) != s for q, s in quartets.items()) == k
    assert solve(len(labels), quartets, k - 1)[1] is None
    return stats


def check_colorings(rng):
    count = 0
    for m in range(3, 12):
        triples = tuple(combinations(range(m), 3))
        for p in (1, 2, 5, 8, 11):
            for _ in range(6):
                actual = frozenset(frozenset(t) for t in rng.sample(triples, min(p, len(triples))))
                assert any(all(not any(edge <= group for group in partition) for edge in actual)
                           for partition in color_partitions(tuple(range(m)), p))
                count += 1
    return count


def check_outer_solver(rng):
    record = []
    for n in (4, 5, 6, 7):
        candidates = tuple(rooted_trees(range(1, n)))
        assessments = 8 if n <= 5 else 3
        for index in range(assessments):
            truth = rng.choice(candidates)
            table = table_for(truth, n)
            if index:
                for q in rng.sample(tuple(table), min(len(table), 1 if n >= 6 else index)):
                    original = table[q]
                    a, b, c, d = (1 << bit for bit in range(n) if q & (1 << bit))
                    table[q] = next(pair for pair in (min(a | b, c | d), min(a | c, b | d),
                                                     min(a | d, b | c)) if pair != original)
            optimum = min(sum(quartet(tree, q) != expected for q, expected in table.items())
                          for tree in candidates)
            for budget in {0, optimum, max(0, optimum - 1)}:
                score, rooted, anchor, stats = solve(n, table, budget)
                assert (rooted is not None) == (optimum <= budget)
                if rooted is not None:
                    replay = sum(quartet((rooted, anchor), q) != expected for q, expected in table.items())
                    assert replay == score <= budget
                record.append((n, budget, optimum, stats["colors"]))
    return {"decisions": len(record), "streamed_color_branches": max(row[3] for row in record),
            "nonzero_budget_no_instances": sum(0 < budget < optimum for _, budget, optimum, _ in record)}


if __name__ == "__main__":
    # Rooted restrictions have unordered children.
    assert merge({0: 1, 1: 2, 2: 4}, (((1, 0), 2),), {}) == (0, ((0, 1), 2))
    rng = Random(172039)
    merges, peak = check_merges(rng)
    print(json.dumps({"merge_bruteforce_comparisons": merges, "largest_merge_search": peak,
                      "hypergraph_coloring_checks": check_colorings(rng),
                      "whole_mqi_checks": check_outer_solver(rng),
                      "exhaustive_five_taxon_tables": exhaustive_five_taxon_merges(),
                      "repair_witness_search": check_repair_witness()}, indent=2, sort_keys=True))
