#!/usr/bin/env python3
"""Independent exact tree/path, cone, transport, and likelihood checks; no Lean call."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json

from certificate import (incidence, internal_clades, leaves, matvec, cone_certificate,
                         positive_transport, compare_trees)

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(None)
def all_trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    first, rest = taxa[0], taxa[1:]
    out = []
    for k in range(len(rest)):
        for extra in combinations(rest, k):
            L = (first,) + extra
            R = tuple(x for x in rest if x not in extra)
            out.extend((a, b) for a in all_trees(L) for b in all_trees(R))
    return tuple(out)


def paths(tree):
    leaf_path, edge_path = {}, {}
    def visit(t, address):
        if isinstance(t, int):
            leaf_path[t] = address
            return {t}
        taxa = visit(t[0], address + (0,)) | visit(t[1], address + (1,))
        if address:
            edge_path[frozenset(taxa)] = address
        return taxa
    visit(tree, ())
    return leaf_path, edge_path


def prefix(a, b):
    out = []
    for x, y in zip(a, b):
        if x != y:
            break
        out.append(x)
    return tuple(out)


def path_row(tree, triple, clades):
    # This implementation uses root addresses/LCA path intervals, not separation sets.
    lp, ep = paths(tree)
    a, b, c = sorted(triple)
    options = [(a, b, c), (a, c, b), (b, c, a)]
    winner = max(range(3), key=lambda k: len(prefix(lp[options[k][0]], lp[options[k][1]])))
    x, y, z = options[winner]
    low = prefix(lp[x], lp[y])
    high = prefix(low, lp[z])
    row = tuple(int(len(high) < len(ep[e]) <= len(low) and low[:len(ep[e])] == ep[e])
                for e in clades)
    return winner, row


def order_key(A):
    supports = [frozenset(j for j, a in enumerate(row) if a) for row in A]
    return tuple(tuple(x <= y for y in supports) for x in supports)


def column_key(A):
    return tuple(sorted(set(zip(*A))))


def run():
    result = {"arithmetic": "integer and fractions.Fraction only", "lean_compiled": False}
    path_checks = 0
    tree_counts = {}
    for n in range(3, 7):
        trees = all_trees(tuple(range(n)))
        tree_counts[n] = len(trees)
        cover = tuple(combinations(range(n), 3))
        for tree in trees:
            labels, A, clades = incidence(tree, cover)
            assert len(clades) == n - 2
            for i, triple in enumerate(cover):
                assert path_row(tree, triple, clades) == (labels[i], A[i])
                path_checks += 1
    assert tree_counts == {3: 3, 4: 15, 5: 105, 6: 945}
    result["rooted_tree_counts"] = tree_counts
    result["independent_path_incidence_checks"] = path_checks

    four_trees = all_trees(tuple(range(4)))
    triples = tuple(combinations(range(4), 3))
    pairs = certificates = 0
    full_cover_classes = None
    for size in range(1, len(triples) + 1):
        for cover in combinations(triples, size):
            observations = [incidence(t, cover)[:2] for t in four_trees]
            adjacency = [[False] * 15 for _ in range(15)]
            for i in range(15):
                for j in range(i, 15):
                    la, A = observations[i]
                    lb, B = observations[j]
                    cert = cone_certificate(A, B) if la == lb else {"equal": False}
                    adjacency[i][j] = adjacency[j][i] = cert["equal"]
                    pairs += 1
                    if cert["equal"]:
                        x = tuple(Q(k + 1, k + 2) for k in range(len(A[0])))
                        positive_transport(A, B, cert["C"], cert["D"], x)
                        certificates += 1
            assert all(adjacency[i][i] for i in range(15))
            assert all(not (adjacency[i][j] and adjacency[j][k]) or adjacency[i][k]
                       for i, j, k in product(range(15), repeat=3))
            if size == 4:
                full_cover_classes = len({tuple(row) for row in adjacency})
    assert full_cover_classes == 15
    result["four_taxon_nonempty_covers"] = 15
    result["four_taxon_unordered_pairs_with_diagonal"] = pairs
    result["four_taxon_exact_certificates_and_transports"] = certificates

    anchors, anchor_pairs, anchor_certificates = {}, 0, 0
    for m in range(2, 5):
        cover = [(0, 1, x) for x in range(2, m + 2)]
        compatible = []
        groups = defaultdict(list)
        for tree in all_trees(tuple(range(m + 2))):
            labels, A, clades = incidence(tree, cover)
            if all(x == 0 for x in labels):
                assert frozenset([0, 1]) in clades
                cols = [frozenset(i for i, a in enumerate(col) if a) for col in zip(*A)]
                assert all(x <= y or y <= x for x in cols for y in cols)
                key = order_key(A)
                groups[key].append(A)
                compatible.append((tree, A, key))
        for i, (_, A, keyA) in enumerate(compatible):
            # Check one exact cone certificate for every pair; compare to an independent row-order test.
            for _, B, keyB in compatible[i:]:
                cert = cone_certificate(A, B)
                assert cert["equal"] == (keyA == keyB)
                anchor_pairs += 1
                if cert["equal"]:
                    x = tuple(Q(j + 2, j + 3) for j in range(len(A[0])))
                    y = positive_transport(A, B, cert["C"], cert["D"], x)
                    assert matvec(A, x) == matvec(B, y)
                    anchor_certificates += 1
        anchors[m] = {"compatible_trees": len(compatible), "ordered_block_classes": len(groups),
                      "class_size_histogram": dict(sorted(Counter(map(len, groups.values())).items()))}
    assert [anchors[m]["compatible_trees"] for m in (2, 3, 4)] == [3, 15, 105]
    assert [anchors[m]["ordered_block_classes"] for m in (2, 3, 4)] == [3, 13, 75]
    result["anchor_cover_classes"] = anchors
    result["anchor_unordered_pairs_with_diagonal"] = anchor_pairs
    result["anchor_exact_certificates_and_transports"] = anchor_certificates

    balanced = ((0, 1), (2, 3))
    ordered = (((0, 1), 2), 3)
    reverse = (((0, 1), 3), 2)
    cover = [(0, 1, 2), (0, 1, 3)]
    signatures = []
    for tree in (balanced, ordered, reverse):
        labels, A, _ = incidence(tree, cover)
        assert labels == (0, 0)
        signatures.append(order_key(A))
    assert len(set(signatures)) == 3
    A = incidence(balanced, cover)[1]
    B = incidence(ordered, cover)[1]
    assert A == ((1, 0), (1, 0)) and B == ((1, 0), (1, 1))
    # At both caterpillar lengths log 2, q_C=1/6 and p_D=5/6.
    score = Q(1, 6)**2 * Q(5, 6)**2
    assert score == Q(25, 1296) > Q(1, 64)
    # Exact identity proving the balanced bound for p+2q=1:
    # 1/64-(p*q)^2 = ((p-2q)^2/8)*(1/8+p*q).
    left_coefficients = [Q(1, 64), Q(0), Q(-1), Q(4), Q(-4)]
    factors = ([Q(1, 8), Q(-1), Q(2)], [Q(1, 8), Q(1), Q(-2)])
    right_coefficients = [sum((factors[0][i] * factors[1][j]
                               for i in range(3) for j in range(3) if i + j == k), Q(0))
                          for k in range(5)]
    assert left_coefficients == right_coefficients
    result["four_taxon_finite_data"] = {"counts": [[0, 1, 1], [2, 0, 0]],
        "balanced_upper_bound": "1/64", "positive_caterpillar_value": str(score),
        "bound_identity": "exact rational polynomial coefficient equality"}

    example = json.loads((ROOT / "checks/example.json").read_text())
    assert compare_trees(example["tree_A"], example["tree_B"], example["cover"])["equal"]
    result["five_taxon_nontrivial_terrace"] = "two different refinements, same exact law family"
    # Invisible columns are kept strictly positive by the transport construction.
    A, B = ((1, 0), (1, 0)), ((1, 1, 0), (1, 1, 0))
    cert = cone_certificate(A, B)
    assert cert["equal"]
    positive_transport(A, B, cert["C"], cert["D"], (Q(2), Q(7)))
    result["invisible_and_duplicate_column_case"] = "passed"

    rejects = 0
    invalid = [(((0, 0), 1), [(0, 1, 2)]), (((0, 1), 2), []),
               (((0, 1), 2), [(0, 1, 9)]), (((0, 1), 2), [(0, 0, 1)]),
               ((0, 1, 2), [(0, 1, 2)])]
    for tree, cover in invalid:
        try:
            incidence(tree, cover)
        except ValueError:
            rejects += 1
        else:
            raise AssertionError("Invalid input was accepted")
    assert rejects == 5
    result["rejected_invalid_inputs"] = rejects
    (ROOT / "checks/verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    run()
