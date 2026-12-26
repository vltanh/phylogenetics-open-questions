#!/usr/bin/env python3
"""Independent exact checks. LCA oracle uses explicit vertices/parent pointers.

No Lean invocation. Finite examples corroborate, but do not prove, the results.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import importlib.util
import json
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compose", ROOT / "algorithm/compose.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


@lru_cache(None)
def trees(taxa):
    """Every unordered rooted binary species tree on distinct given taxa."""
    taxa = tuple(taxa)
    if len(taxa) == 1:
        return (taxa[0],)
    ans = []
    first, rest = taxa[0], taxa[1:]
    for k in range(len(rest)):
        for selected in combinations(rest, k):
            left = (first,) + selected
            right = tuple(x for x in rest if x not in selected)
            for l in trees(left):
                for r in trees(right):
                    ans.append((l, r))
    return tuple(ans)


def graph_score(gene, species):
    """Completely separate scoring oracle, without words or common prefixes."""
    parent, leaf_vertex = {}, {}
    serial = [0]
    def make(t, p=None):
        v = serial[0]
        serial[0] += 1
        parent[v] = p
        if isinstance(t, str):
            assert t not in leaf_vertex
            leaf_vertex[t] = v
        else:
            make(t[0], v)
            make(t[1], v)
        return v
    make(species)
    def lca(u, v):
        ancestors = set()
        while u is not None:
            ancestors.add(u)
            u = parent[u]
        while v not in ancestors:
            v = parent[v]
        return v
    def reconcile(t):
        if isinstance(t, str):
            return leaf_vertex[t], 0
        lv, lc = reconcile(t[0])
        rv, rc = reconcile(t[1])
        image = lca(lv, rv)
        return image, lc + rc + (1 if image in (lv, rv) else 0)
    return reconcile(gene)[1]


def primitive_leaves(t):
    if isinstance(t, str):
        return [t]
    return primitive_leaves(t[0]) + primitive_leaves(t[1])


def apparent_count(t):
    if isinstance(t, str):
        return 0
    return (apparent_count(t[0]) + apparent_count(t[1]) +
            bool(set(primitive_leaves(t[0])) & set(primitive_leaves(t[1]))))


def comb(forest):
    result = forest[0]
    for t in forest[1:]:
        result = (result, t)
    return result


def balanced(forest):
    if len(forest) == 1:
        return forest[0]
    m = len(forest) // 2
    return balanced(forest[:m]), balanced(forest[m:])


def connected_independent(forest):
    sets = [set(primitive_leaves(t)) for t in forest]
    seen = {0}
    while True:
        new = seen | {j for i in seen for j in range(len(forest)) if sets[i] & sets[j]}
        if new == seen:
            return len(seen) == len(forest)
        seen = new


def vertex_paths(t):
    ans = [()]
    if not isinstance(t, str):
        for direction in (0, 1):
            ans.extend((direction,) + p for p in vertex_paths(t[direction]))
    return ans


def insert_unused_species(t, p, label):
    if not p:
        return t, label
    assert not isinstance(t, str)
    if p[0] == 0:
        return insert_unused_species(t[0], p[1:], label), t[1]
    return t[0], insert_unused_species(t[1], p[1:], label)


def main():
    rng = random.Random(20052014)
    counts = Counter()
    def check(forest, joined, taxa):
        source_counts = sum((Counter(primitive_leaves(t)) for t in forest), Counter())
        assert Counter(primitive_leaves(joined)) == source_counts
        counts["multiplicity_checks"] += 1
        assert apparent_count(joined) == sum(apparent_count(t) for t in forest) + len(forest) - 1
        counts["apparent_duplication_checks"] += 1
        src, target = [], []
        for s in trees(taxa):
            f = sum(graph_score(t, s) for t in forest)
            g = graph_score(joined, s)
            assert g == f + len(forest) - 1
            assert module.path_score(joined, s) == g
            src.append(f)
            target.append(g)
            counts["objective_identities"] += 1
        a, b = min(src), min(target)
        assert b == a + len(forest) - 1
        assert [i for i, v in enumerate(src) if v == a] == [i for i, v in enumerate(target) if v == b]
        assert [v - a for v in src] == [v - b for v in target]
        for k in range(max(src) + 2):
            assert any(v <= k for v in src) == any(v <= k + len(forest) - 1 for v in target)
            counts["threshold_checks"] += 1
        counts["minimum_set_checks"] += 1

    # Exhaust all common-anchor pairs with at most four distinct species.
    for n in range(1, 5):
        taxa = tuple("abcd"[:n])
        pool = []
        for k in range(n):
            for subset in combinations(taxa[1:], k):
                pool.extend(trees((taxa[0],) + subset))
        for forest in product(pool, repeat=2):
            check(forest, tuple(forest), taxa)
        # Fully exhaustive triples for n<=3, deterministic larger samples otherwise.
        triples = product(pool, repeat=3) if n <= 3 else [tuple(rng.choice(pool) for _ in range(3)) for _ in range(80)]
        for forest in triples:
            check(forest, comb(forest), taxa)
            check(forest, balanced(forest), taxa)
        # Arbitrary five-tree source topologies, including missing taxa/singletons.
        for _ in range(60):
            forest = tuple(rng.choice(pool) for _ in range(5))
            for joined in (comb(forest), balanced(forest)):
                assert max(Counter(primitive_leaves(joined)).values()) <= 5
                assert apparent_count(joined) == 4
                check(forest, joined, taxa)
                counts["five_copy_instances"] += 1

    # Shared-label lemma with repeated gene labels, not just singly labeled inputs.
    taxa = tuple("abc")
    repeated_pool = list(trees(taxa)) + [(a, (a, b)) for a, b in product(taxa, repeat=2)]
    for l, r in product(repeated_pool, repeat=2):
        if set(primitive_leaves(l)) & set(primitive_leaves(r)):
            check((l, r), (l, r), taxa)
            counts["repeated_label_pairs"] += 1

    # Every support triple on four species: test connection and BFS rejection separately.
    taxa = tuple("abcd")
    support_trees = [trees(c)[0] for k in range(1, 5) for c in combinations(taxa, k)]
    for forest in product(support_trees, repeat=3):
        connected = connected_independent(forest)
        try:
            out = module.compose(forest)
        except ValueError:
            assert not connected
            counts["disconnected_rejections"] += 1
            continue
        assert connected
        assert sorted(out["order"]) == list(range(3))
        aggregate = set(primitive_leaves(forest[out["order"][0]]))
        for i, a in zip(out["order"][1:], out["witness_species"]):
            assert a in aggregate & set(primitive_leaves(forest[i]))
            aggregate.update(primitive_leaves(forest[i]))
        assert out["input_leaves"] == out["output_leaves"]
        check(forest, out["joined"], taxa)
        counts["connected_forests"] += 1

    # Unique-label boundary, true species tree itself supplies zero.
    for n in range(1, 7):
        for g in trees(tuple("abcdef"[:n])):
            assert graph_score(g, g) == 0
            counts["unique_label_zero_checks"] += 1

    # Actual graph insertion of an unused species at every vertex. This independently
    # checks the source-model bridge from superset species trees to the used taxa.
    for n in range(1, 5):
        taxa = tuple("abcd"[:n])
        genes = list(trees(taxa)) + [(a, (a, b)) for a, b in product(taxa, repeat=2)]
        for s in trees(taxa):
            for p in vertex_paths(s):
                enlarged = insert_unused_species(s, p, "unused")
                for g in genes:
                    assert graph_score(g, s) == graph_score(g, enlarged)
                    counts["unused_species_insertions"] += 1

    # Exact rational approximation transfer; includes nonzero offsets and eps=0.
    for k, c, num, den in product(range(1, 9), range(7), range(6), range(1, 6)):
        eps = Fraction(num, den)
        for score in range(k, 30):
            if score + c <= (1 + eps) * (k + c):
                assert score <= (1 + (c + 1) * eps) * k
                counts["approximation_checks"] += 1

    # A disconnected join need not add an obligatory event.
    assert graph_score(("a", "b"), ("a", "b")) == 0
    # Different overlaps suffice: no one species lies in all three input trees.
    witness = [("a", "b"), ("b", "c"), ("c", "d")]
    assert not set.intersection(*(set(primitive_leaves(t)) for t in witness))
    check(witness, module.compose(witness)["joined"], tuple("abcd"))
    report = {"status": "pass", "counts": dict(sorted(counts.items())),
              "oracle": "explicit parent-pointer species-tree LCA", "seed": 20052014,
              "lean_compiled": False}
    (ROOT / "checks/results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
