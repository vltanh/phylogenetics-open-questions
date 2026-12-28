#!/usr/bin/env python3
"""Independent checks using literal rooted trees, not abstract score variables.

Enumerate every nonbinary rooted phylogenetic tree on 3--7 labelled leaves.
For each ingroup graph, a min-over-supersets transform computes the true optimum
over the enumerated trees. Also test the partner injection and executable solver.
No Lean process is started by this script.
"""

from __future__ import annotations

import importlib.util
import itertools
import json
import time
from functools import lru_cache
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("common_outgroup_solver", ROOT / "solver.py")
solver = importlib.util.module_from_spec(spec)
assert spec and spec.loader
spec.loader.exec_module(solver)


def partitions(items):
    if not items:
        yield ()
        return
    head, *tail = items
    for rest in partitions(tuple(tail)):
        yield ((head,),) + rest
        for i, block in enumerate(rest):
            yield rest[:i] + ((head,) + block,) + rest[i + 1:]


@lru_cache(None)
def trees(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    answer = []
    for parts in partitions(leaves):
        if len(parts) == 1:
            continue
        for children in itertools.product(*(trees(tuple(block)) for block in parts)):
            answer.append(tuple(children))
    return tuple(answer)


def descendant_clusters(tree):
    if isinstance(tree, int):
        return 1 << tree, []
    masks, clusters = [], []
    for child in tree:
        mask, child_clusters = descendant_clusters(child)
        masks.append(mask)
        clusters.extend(child_clusters)
    whole = 0
    for mask in masks:
        whole |= mask
    return whole, clusters + [whole]


def displays(clusters, x, y, z):
    need, avoid = (1 << x) | (1 << y), 1 << z
    return any(mask & need == need and not mask & avoid for mask in clusters)


def triplets(clusters, n):
    result = set()
    for a, b, c in itertools.combinations(range(n), 3):
        choices = [(a, b, c), (a, c, b), (b, c, a)]
        hits = [t for t in choices if displays(clusters, *t)]
        assert len(hits) <= 1, "literal tree displayed conflicting resolutions"
        result.update(hits)
    return result


def covered(mask, pairs, m):
    seen = 0
    for i, (x, y) in enumerate(pairs):
        if mask >> i & 1:
            seen |= (1 << x) | (1 << y)
    return seen == (1 << m) - 1


def main():
    started = time.monotonic()
    summaries = []
    partner_checks = 0
    graph_checks = 0
    tree_checks = 0
    for m in range(2, 7):
        n, outgroup = m + 1, m
        pairs = list(itertools.combinations(range(m), 2))
        limit = 1 << len(pairs)
        best = [comb(n, 3) + 1] * limit
        all_trees = trees(tuple(range(n)))
        for tree in all_trees:
            _, clusters = descendant_clusters(tree)
            shown = triplets(clusters, n)
            mask = sum(1 << i for i, (x, y) in enumerate(pairs)
                       if (x, y, outgroup) in shown)
            best[mask] = min(best[mask], len(shown))
            if covered(mask, pairs, m):
                partner = {}
                for i, (x, y) in enumerate(pairs):
                    if mask >> i & 1:
                        partner.setdefault(x, y)
                        partner.setdefault(y, x)
                encoded = set()
                for x, y in itertools.permutations(range(m), 2):
                    if displays(clusters, x, y, outgroup):
                        t = (x, y, outgroup)
                    else:
                        t = (x, partner[x], y)
                    assert len(set(t)) == 3 and displays(clusters, *t)
                    assert t not in encoded, (tree, t)
                    encoded.add(t)
                    partner_checks += 1
                assert len(encoded) == m * (m - 1)
            tree_checks += 1
        # Exact optimum over all trees whose outgroup-pair set contains R.
        for bit in range(len(pairs)):
            for mask in range(limit):
                if not mask >> bit & 1:
                    best[mask] = min(best[mask], best[mask | 1 << bit])
        count = 0
        for mask in range(limit):
            if not covered(mask, pairs, m):
                continue
            assert best[mask] == comb(m, 2), (m, mask, best[mask])
            data = {"triplets": [[str(x), str(y), "z"]
                      for i, (x, y) in enumerate(pairs) if mask >> i & 1]}
            result = solver.solve(data)
            assert result["optimal_total_triplets"] == best[mask]
            assert result["optimal_additional_triplets"] == best[mask] - mask.bit_count()
            count += 1
        graph_checks += count
        summaries.append({"ingroup_leaves": m, "all_literal_trees": len(all_trees),
                          "covered_input_graphs": count})
    family_checks = 0
    for s in range(2, 18):
        m, n = 2 * s, 2 * s + 1
        tree = (tuple(range(s)), tuple(range(s, m)), m)
        _, clusters = descendant_clusters(tree)
        build_triplets = triplets(clusters, n)
        actual = len(build_triplets)
        _, canonical_clusters = descendant_clusters((tuple(range(m)), m))
        shared = build_triplets & triplets(canonical_clusters, n)
        assert actual == s * (s - 1) * (s + 1)
        for dense in (False, True):
            pairs = [(offset + i, offset + j) for offset in (0, s)
                     for i, j in itertools.combinations(range(s), 2)
                     if dense or i == 0]
            data = {"triplets": [[str(x), str(y), "z"] for x, y in pairs]}
            result = solver.solve(data)
            assert result["build_total_triplets"] == actual
            assert result["optimal_total_triplets"] == s * (2 * s - 1)
            if dense:
                assert len(pairs) == s * (s - 1)
                assert shared == {(x, y, m) for x, y in pairs}
                assert result["optimal_additional_triplets"] == s * s
                assert result["build_additional_triplets"] == s * s * (s - 1)
            else:
                assert len(pairs) == 2 * s - 2
            family_checks += 1
    rejected = [None, {}, {"triplets": []}, {"triplets": [["a", "a", "z"]]},
                {"triplets": [["a", "b", "z"], ["c", "d", "q"]]},
                {"triplets": [["a", 1, "z"]]},
                {"outgroup": "q", "triplets": [["a", "b", "z"]]}]
    for data in rejected:
        try:
            solver.solve(data)
        except ValueError:
            pass
        else:
            raise AssertionError(("accepted invalid input", data))
    duplicate = solver.solve({"triplets": [["a", "b", "z"], ["b", "a", "z"]]})
    assert duplicate["unique_input_triplets"] == 1
    assert duplicate["duplicate_input_triplets_removed"] == 1
    assert solver.quote_taxon("a'b") == "'a''b'"
    # The ambient-leaf promise cannot be silently dropped: the unused ingroup
    # leaf 2 permits only two displays, below C(3,2), on R={01|3}.
    _, padded_clusters = descendant_clusters(((0, 1), 2, 3))
    assert (0, 1, 3) in triplets(padded_clusters, 4)
    assert len(triplets(padded_clusters, 4)) == 2 < comb(3, 2)
    result = {"status": "passed", "lean_compiled": False,
              "literal_trees": tree_checks, "covered_graph_optima": graph_checks,
              "injection_pairs": partner_checks, "family_instances": family_checks,
              "invalid_inputs_rejected": len(rejected), "sizes": summaries,
              "two_tree_shared_inputs_checked": True,
              "unused_taxon_counterexample_checked": True,
              "elapsed_seconds": round(time.monotonic() - started, 3)}
    (ROOT / "checks" / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
