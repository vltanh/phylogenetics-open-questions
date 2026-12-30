"""Compare the solver with exhaustive rooted tree enumeration and explicit label cuts."""

from __future__ import annotations

import ast
import importlib.util
import itertools
import json
from functools import lru_cache
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "common_outgroup_solver", ROOT / "solver.py"
)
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
            yield rest[:i] + ((head,) + block,) + rest[i + 1 :]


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


def data_of(triples):
    return {"triplets": [list(map(str, t)) for t in sorted(triples)]}


def explicit(output, n):
    """The fixture labels are integers enclosed in single quotes."""

    def parse(x):
        return int(x) if isinstance(x, str) else tuple(parse(y) for y in x)

    tree = parse(ast.literal_eval(output["build_newick"][:-1]))
    leaves, masks = descendant_clusters(tree)
    assert leaves == (1 << n) - 1
    got = triplets(masks, n)
    assert len(got) == output["build_total_triplets"]
    return got


def general_checks():
    sizes = {}
    for n in range(3, 6):
        universe = set(range(n))
        best = {}
        common = {}
        for tree in trees(tuple(range(n))):
            _, masks = descendant_clusters(tree)
            shown = triplets(masks, n)
            for k in range(1, len(shown) + 1):
                for part in itertools.combinations(shown, k):
                    if set().union(*part) != universe:
                        continue
                    R = frozenset(part)
                    best[R] = min(best.get(R, len(shown)), len(shown))
                    if n <= 4:
                        common[R] = common.get(R, shown) & shown
        sizes[str(n)] = len(best)
        for R, opt in best.items():
            got = solver.build(data_of(R))
            B = explicit(got, n)
            assert R <= B and opt <= len(B)
            assert got["build_additional_triplets"] == len(B) - len(R)
            assert got["optimal_total_lower_bound"] <= opt
            assert got["optimal_additional_lower_bound"] <= opt - len(R)
            assert len(B) == opt
            if n <= 4:
                tests = [B]
                for x, y, z in itertools.permutations(range(n), 3):
                    if x >= y:
                        continue
                    union = R | {(x, y, z)}
                    try:
                        out = solver.build(data_of(union))
                    except ValueError:
                        assert union not in best
                    else:
                        assert union in best
                        tests.append(explicit(out, n))
                assert set.intersection(*tests) == common[R]
    for n in range(5, 22):
        m = n // 2
        groups = [range(m), range(m, n - 1)]
        R = {(x, y, n - 1) for g in groups for x, y in itertools.combinations(g, 2)}
        out = solver.build(data_of(R))
        B = explicit(out, n)
        H = {(x, y, n - 1) for x, y in itertools.combinations(range(n - 1), 2)}
        assert B & H == R and len(H) == out["optimal_total_lower_bound"]
        assert 2 * len(B - R) == (n - 3) * len(H - R)
        assert 2 * len(B) == 2 * len(H) + (n // 2) * ((n - 1) // 2) * (n - 5)
    try:
        solver.build(data_of({(0, 1, 2), (0, 2, 1)}))
    except ValueError:
        pass
    else:
        raise AssertionError("conflicting triples accepted")
    assert (
        solver.build({"triplets": [["a'b", "x", "c"], ["x", "a'b", "c"]]})[
            "build_newick"
        ]
        == "(('a''b','x'),'c');"
    )
    return sizes


def cut_checks():
    """Check extraction on every feasible literal tree, then the scaled witnesses."""
    n = 7
    vertices = {0, 1, 2}
    source = 0
    terminal = 2
    anchors = {3, 4}
    edges = [(0, 1, 5), (1, 2, 6)]
    R = {(0, x, terminal) for x in anchors} | set(edges)
    feasible = []
    for tree in trees(tuple(range(n))):
        _, masks = descendant_clusters(tree)
        if any(not displays(masks, *t) for t in R):
            continue
        shown = triplets(masks, n)
        feasible.append(shown)
        S = {x for x in vertices if displays(masks, source, x, terminal)}
        crossing = {j for u, v, j in edges if (u in S) != (v in S)}
        assert source in S and terminal not in S and crossing
        assert {(3, 4, j) for j in crossing} <= shown - R
    assert feasible
    core = set.intersection(*feasible)
    assert not {(3, 4, j) for _, _, j in edges} & core
    for S in ({0}, {0, 1}):
        cut = {j for u, v, j in edges if (u in S) != (v in S)}
        P = tuple(S)
        Q = tuple(vertices - S)

        def cluster(xs):
            return xs if len(xs) > 1 else xs[0]

        K = (cluster(P), *anchors, *({5, 6} - cut))
        literal = ((K, cluster(Q)), *cut)
        assert triplets(descendant_clusters(literal)[1], n) in feasible
    samples = 0
    # The multiplicities are stored as cardinalities of equally placed leaves.
    for assignment in itertools.product(range(3), repeat=6):
        G = [
            (u, v, j)
            for (u, v), j in zip(itertools.combinations(range(4), 2), assignment)
            if j
        ]
        if {j for _, _, j in G} != {1, 2} or {
            w for u, v, _ in G for w in (u, v)
        } != set(range(4)):
            continue
        q = 2
        r = q * 5
        b = 4 + 2 * r
        a = 6 * b * b + 2 + r * 2 * 4**2
        N = a + b
        demand = a + r * len(G)
        delta = a * (a - 1) * r
        for S in ({0}, {0, 1}, {0, 2}, {0, 1, 2}):
            k = len({j for u, v, j in G if (u in S) != (v in S)})
            p = len(S)
            w = 4 - p
            K = a + p + (2 - k) * r
            Y = K + w
            total = (
                comb(Y, 2) * (N - Y)
                + comb(K, 2) * (Y - K)
                + comb(w, 2) * (N - w)
                + comb(p, 2) * (N - p)
            )
            assert delta * k <= 2 * (total - demand) <= 2 * total < delta * (k + 1)
            if k:
                assert 2 * q * total <= (q + 1) * delta * k
            samples += 1
    return {"feasible": len(feasible), "scaled": samples}


def main():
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
            mask = sum(
                1 << i for i, (x, y) in enumerate(pairs) if (x, y, outgroup) in shown
            )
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
            data = {
                "triplets": [
                    [str(x), str(y), "z"]
                    for i, (x, y) in enumerate(pairs)
                    if mask >> i & 1
                ]
            }
            result = solver.solve(data)
            assert result["optimal_total_triplets"] == best[mask]
            assert (
                result["optimal_additional_triplets"] == best[mask] - mask.bit_count()
            )
            count += 1
        graph_checks += count
        summaries.append(
            {
                "ingroup_leaves": m,
                "all_literal_trees": len(all_trees),
                "covered_input_graphs": count,
            }
        )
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
            pairs = [
                (offset + i, offset + j)
                for offset in (0, s)
                for i, j in itertools.combinations(range(s), 2)
                if dense or i == 0
            ]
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
    rejected = [
        None,
        {},
        {"triplets": [["a", "b", "z"]], "outgroup": None},
        {"triplets": []},
        {"triplets": [["a", "a", "z"]]},
        {"triplets": [["a", "b", "z"], ["c", "d", "q"]]},
        {"triplets": [["a", 1, "z"]]},
        {"outgroup": "q", "triplets": [["a", "b", "z"]]},
    ]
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
    # An unused ingroup leaf 2 permits two displays on R={01|3}, below C(3,2).
    _, padded_clusters = descendant_clusters(((0, 1), 2, 3))
    assert (0, 1, 3) in triplets(padded_clusters, 4)
    assert len(triplets(padded_clusters, 4)) == 2 < comb(3, 2)
    result = {
        "status": "passed",
        "model": "literal rooted trees",
        "literal_trees": tree_checks,
        "covered_graph_optima": graph_checks,
        "injection_pairs": partner_checks,
        "family_instances": family_checks,
        "invalid_inputs_rejected": len(rejected),
        "sizes": summaries,
        "two_tree_shared_inputs_checked": True,
        "unused_taxon_counterexample_checked": True,
        "general": general_checks(),
        "cuts": cut_checks(),
    }
    assert result == json.loads((ROOT / "checks/verification.json").read_text())
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
