#!/usr/bin/env python3
"""Audit every rooted tree and every locally optimal Wheeler profile in the fixtures."""

from collections import Counter
from functools import cache
from itertools import combinations, product
import json


STATES = {"A": 1, "C": 2, "G": 4, "T": 8, "-": 16}
GAP = STATES["-"]
SEQUENCES = ("AACCCGTTATGGCCA", "AGTTCCATGGAACCC", "CCAGTTAACCCTGGA", "GACCCGTTATGGCCA")
ALIGNMENT = (
    "AACCCGTT----ATGG--CCA",
    "----AGTT--CCATGGAACCC",
    "--CCAGTTAACCCTGG----A",
    "GACCCGTT----ATGG--CCA",
)
QUARTETS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def encode(row):
    return tuple(STATES[a] for a in row)


def merge_column(left, right):
    shared = left & right
    return (0, shared) if shared else (1, left | right)


@cache
def pair_profiles(left, right):
    """Minimum pair cost and all distinct minimum-score median profiles."""
    if right < left:
        return pair_profiles(right, left)

    @cache
    def visit(i, j):
        if i == len(left) and j == len(right):
            return 0, {()}
        predecessors = []
        if i < len(left):
            predecessors.append((left[i], GAP, i + 1, j))
        if j < len(right):
            predecessors.append((GAP, right[j], i, j + 1))
        if i < len(left) and j < len(right):
            predecessors.append((left[i], right[j], i + 1, j + 1))
        score = float("inf")
        profiles = set()
        for u, v, new_i, new_j in predecessors:
            step_cost, median_column = merge_column(u, v)
            tail_cost, tails = visit(new_i, new_j)
            candidate = step_cost + tail_cost
            if candidate < score:
                score = candidate
                profiles.clear()
            if candidate == score:
                if median_column == GAP:
                    profiles.update(tails)
                else:
                    profiles.update((median_column,) + tail for tail in tails)
        return score, profiles

    cost, profiles = visit(0, 0)
    return cost, frozenset(profiles)


@cache
def rooted_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    trees = []
    for extra in range(len(labels) - 1):
        for rest in combinations(labels[1:], extra):
            left = (labels[0],) + rest
            right = tuple(x for x in labels if x not in left)
            trees.extend(product(rooted_trees(left), rooted_trees(right)))
    return tuple(trees)


def downpass_scores(sequences):
    @cache
    def visit(tree):
        if isinstance(tree, int):
            return {sequences[tree]: 0}
        left, right = tree
        profiles = {}
        for (u, u_cost), (v, v_cost) in product(visit(left).items(), visit(right).items()):
            merge_cost, medians = pair_profiles(u, v)
            total = u_cost + v_cost + merge_cost
            for median in medians:
                profiles[median] = min(profiles.get(median, total), total)
        return profiles

    return {tree: min(visit(tree).values()) for tree in rooted_trees(tuple(range(len(sequences))))}


def cherry(tree):
    """Return any pair of siblings in a rooted quartet."""
    a, b = tree
    if isinstance(a, int) and isinstance(b, int):
        return tuple(sorted((a, b)))
    return cherry(b if isinstance(a, int) else a)


def split_index(tree):
    side = cherry(tree)
    other = tuple(x for x in range(4) if x not in side)
    return QUARTETS.index(tuple(sorted((side, other))))


def fitch(tree, column):
    if isinstance(tree, int):
        return column[tree], 0
    left_set, left_cost = fitch(tree[0], column)
    right_set, right_cost = fitch(tree[1], column)
    cost, states = merge_column(left_set, right_set)
    return states, left_cost + right_cost + cost


def static_ancestral_cost(tree, column):
    """Independent per-column minimum using all five assignments at each node."""
    def visit(node):
        if isinstance(node, int):
            return {column[node]: 0}
        left, right = (visit(child) for child in node)
        return {
            a: min(cost + (a != b) for b, cost in left.items())
            + min(cost + (a != b) for b, cost in right.items())
            for a in STATES.values()
        }

    return min(visit(tree).values())


def alignment_statistics(sequences, trees):
    """Count all optimal SP alignments and independently minimize parsimony."""
    n = len(sequences)
    end = tuple(map(len, sequences))
    zero = (0,) * len(trees)
    column_stats = {}
    for column in product(STATES.values(), repeat=n):
        sp = sum(a != b for a, b in combinations(column, 2))
        mp = tuple(fitch(t, column)[1] for t in trees)
        assert mp == tuple(static_ancestral_cost(t, column) for t in trees)
        column_stats[column] = sp, mp

    @cache
    def visit(at):
        if at == end:
            return 0, 1, (zero,), zero
        sp_min = float("inf")
        sp_count = 0
        sp_mp_vectors = set()
        mp_min = [float("inf")] * len(trees)
        available = sum(1 << i for i, (x, size) in enumerate(zip(at, end)) if x < size)
        pending = tuple(row[i] if i < len(row) else GAP for row, i in zip(sequences, at))
        mask = available
        while mask:
            steps = tuple((mask >> i) & 1 for i in range(n))
            column = tuple(letter if step else GAP for letter, step in zip(pending, steps))
            following = tuple(x + step for x, step in zip(at, steps))
            suffix_sp, suffix_count, suffix_vectors, suffix_mp = visit(following)
            sp, mp = column_stats[column]
            for i, (m, future) in enumerate(zip(mp, suffix_mp)):
                mp_min[i] = min(mp_min[i], m + future)
            score = sp + suffix_sp
            if score < sp_min:
                sp_min, sp_count = score, 0
                sp_mp_vectors.clear()
            if score == sp_min:
                sp_count += suffix_count
                sp_mp_vectors.update(tuple(a + b for a, b in zip(mp, v)) for v in suffix_vectors)
            mask = (mask - 1) & available
        return sp_min, sp_count, tuple(sorted(sp_mp_vectors)), tuple(mp_min)

    sp, aligns, static_vectors, mp = visit((0,) * n)
    return {
        "sp_optimum": sp,
        "sp_minimizers": aligns,
        "parsimony_vectors_on_sp_minimizers": static_vectors,
        "parsimony_global_minima_by_topology": mp,
        "prefix_states": visit.cache_info().currsize,
    }


def witness_scores(row_count, trees):
    witness = ALIGNMENT[:row_count]
    assert tuple(s.replace("-", "") for s in witness) == SEQUENCES[:row_count]
    columns = tuple(zip(*(map(encode, witness))))
    assert all(any(a != GAP for a in col) for col in columns)
    sp = sum(a != b for col in columns for a, b in combinations(col, 2))
    mp = tuple(sum(fitch(t, col)[1] for col in columns) for t in trees)
    return sp, mp


def main():
    sequences = tuple(map(encode, SEQUENCES))
    triple_trees = ((0, (1, 2)),)
    triple = alignment_statistics(sequences[:3], triple_trees)
    assert tuple(triple.values()) == (30, 1, ((15,),), (15,), 4096)
    assert witness_scores(3, triple_trees) == (30, (15,))
    trace_counts = []
    for i, j in combinations(range(3), 2):
        cost, medians = pair_profiles(sequences[i], sequences[j])
        root_costs = sorted({pair_profiles(m, sequences[3 - i - j])[0] for m in medians})
        trace_counts.append((cost, len(medians), root_costs))
    assert trace_counts == [(9, 8, [7]), (9, 8, [7]), (9, 2, [7])]
    triple["cherry_scores_profile_counts_root_scores"] = trace_counts
    triple["rooted_trees"] = len(rooted_trees((0, 1, 2)))

    quartet = alignment_statistics(sequences, QUARTETS)
    assert tuple(quartet.values()) == (
        51, 6, ((18, 18, 18), (19, 19, 17), (20, 20, 16)), (18, 18, 16), 65536
    )
    assert witness_scores(4, QUARTETS) == (51, (20, 20, 16))
    distributions = [Counter() for _ in QUARTETS]
    for t, score in downpass_scores(sequences).items():
        distributions[split_index(t)][score] += 1
    assert [dict(sorted(d.items())) for d in distributions] == [
        {18: 3, 19: 2}, {18: 3, 19: 2}, {17: 5}
    ]
    quartet["rooted_trees_by_split_and_score"] = distributions
    print(json.dumps({"three_tips": triple, "four_tips": quartet}, indent=2))


if __name__ == "__main__":
    main()
