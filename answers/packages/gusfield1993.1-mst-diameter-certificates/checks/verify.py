#!/usr/bin/env python3
"""Independent finite checks; no Lean invocation and no claim of proving theorems."""
import itertools
import json
import random
from fractions import Fraction
from pathlib import Path

from certificate import (certify, cut_matrix, indel_distance, jsonable,
                         matrix_from_strings, mst, propose_weights)


def prufer_tree(code, n):
    degree = [1] * n
    for x in code:
        degree[x] += 1
    edges = []
    for x in code:
        y = next(i for i in range(n) if degree[i] == 1)
        edges.append((x, y))
        degree[x] -= 1
        degree[y] -= 1
    ends = [i for i in range(n) if degree[i] == 1]
    edges.append(tuple(ends))
    return edges


def tree_data(n, edges, weights):
    adj = [[] for _ in range(n)]
    for (a, b), w in zip(edges, weights):
        adj[a].append((b, w))
        adj[b].append((a, w))
    leaves = [i for i in range(n) if len(adj[i]) == 1]
    distance = []
    for start in leaves:
        ds = {start: Fraction()}
        todo = [start]
        while todo:
            x = todo.pop()
            for y, w in adj[x]:
                if y not in ds:
                    ds[y] = ds[x] + w
                    todo.append(y)
        distance.append([ds[x] for x in leaves])
    sides = []
    for a, b in edges:
        seen, todo = {a}, [a]
        while todo:
            x = todo.pop()
            for y, _ in adj[x]:
                if {x, y} == {a, b} or y in seen:
                    continue
                seen.add(y)
                todo.append(y)
        sides.append({i for i, x in enumerate(leaves) if x in seen})
    return distance, sides


def main():
    counts = {}
    words = [tuple(x) for n in range(4) for x in itertools.product("01", repeat=n)]
    d = matrix_from_strings(words)
    certify(d)
    counts["indel_pair_distances"] = len(words) ** 2

    sharp_count = 0
    for m in range(1, 6):
        for a in range(4):
            for b in range(a, 5):
                strings = [tuple([i] * a) for i in range(m)] + [tuple([m] * b), tuple([m + 1] * b)]
                result = certify(matrix_from_strings(strings))
                assert result["mst"] == 2 * m * a + 2 * b
                assert result["diameter"] == 2 * b
                assert result["base_lower_bound"] == m * a + 2 * b
                # The concrete empty-centred tree attains exactly this lower bound.
                assert sum(indel_distance(x, ()) for x in strings) == result["best_lower_bound"]
                sharp_count += 1
    counts["homopolymer_families_including_zero_radii"] = sharp_count

    rng = random.Random(1993)
    mst_cases = 0
    enumerated_trees = 0
    for n in range(2, 6):
        candidates = [prufer_tree(code, n) for code in itertools.product(range(n), repeat=n - 2)]
        for _ in range(8):
            raw = [[Fraction() for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    raw[i][j] = raw[j][i] = Fraction(rng.randrange(9), rng.randrange(1, 4))
            expected = min(sum((raw[i][j] for i, j in tree), Fraction()) for tree in candidates)
            assert mst(raw)[0] == expected
            mst_cases += 1
            enumerated_trees += len(candidates)
    counts["nonnegative_graph_mst_cases"] = mst_cases
    counts["spanning_trees_enumerated_for_mst_checks"] = enumerated_trees

    additive_cases = 0
    for n in range(3, 12):
        for _ in range(6):
            edges = prufer_tree([rng.randrange(n) for _ in range(n - 2)], n)
            weights = [Fraction(rng.randrange(5), rng.randrange(1, 4)) for _ in edges]
            d, sides = tree_data(n, edges, weights)
            result = certify(d, sides, weights)
            assert result["residual_mst"] == result["residual_diameter"] == 0
            assert result["cut_lower_bound"] == sum(weights, Fraction())
            additive_cases += 1
    counts["weighted_tree_cut_decompositions"] = additive_cases

    example = json.loads((Path(__file__).parent / "rectangle.json").read_text())
    d = [[Fraction(v) for v in row] for row in example["matrix"]]
    sides = [set(c["side"]) for c in example["cuts"]]
    weights = [Fraction(c["weight"]) for c in example["cuts"]]
    rectangle = certify(d, sides, weights)
    assert rectangle["mst"] == rectangle["cut_lower_bound"] == 7
    assert rectangle["base_lower_bound"] == 6
    c = cut_matrix(4, sides, weights)
    r = [[d[i][j] - c[i][j] for j in range(4)] for i in range(4)]
    assert any(r[i][k] > r[i][j] + r[j][k] for i in range(4) for j in range(4) for k in range(4))
    counts["nonmetric_residual_certificate"] = 1
    proposed, proposal = propose_weights(d, sides)
    optimized = certify(d, sides, proposed)
    assert optimized["best_lower_bound"] == 7
    counts["lp_proposal_rechecked_rationally"] = 1

    zero = certify([[Fraction(), Fraction()], [Fraction(), Fraction()]])
    assert zero["mst_certified_optimal"] and zero["mst_approximation_ratio_upper"] is None
    for bad_d, bad_sides, bad_weights in [
        ([[Fraction(0), Fraction(1), Fraction(3)], [Fraction(1), Fraction(0), Fraction(1)],
          [Fraction(3), Fraction(1), Fraction(0)]], [], []),
        (d, [{0}], [Fraction(100)]),
    ]:
        try:
            certify(bad_d, bad_sides, bad_weights)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid certificate input was accepted")
    counts["invalid_inputs_rejected"] = 2
    counts["all_zero_ratio_boundary"] = 1

    report = {"status": "passed", "kind": "independent finite rational checks; not Lean compilation",
              "counts": counts, "rectangle": rectangle, "optimization": proposal}
    target = Path(__file__).parent / "results.json"
    target.write_text(json.dumps(jsonable(report), indent=2) + "\n")
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
