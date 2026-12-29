"""Independent exact rational checks."""

import json
from fractions import Fraction as Q
from itertools import product as tuples
from pathlib import Path

from recover import (
    certificate,
    conditional_score,
    hmm_score,
    hmm_word_probability,
    product,
    recover_from_distribution,
    score,
    validate_library,
)


def rooted_tree_emissions(edges, leaves, mu=Q(1, 10)):
    """Binary equal-input mutation sum on a rooted tree, unsuppressed."""
    vertices = sorted({v for e in edges for v in e})
    internal = [v for v in vertices if v not in leaves]
    roots = set(vertices) - {b for a, b in edges}
    assert len(roots) == 1
    ans = []
    for observed in tuples((0, 1), repeat=len(leaves)):
        total = Q(0)
        for hidden in tuples((0, 1), repeat=len(internal)):
            value = dict(zip(leaves, observed)) | dict(zip(internal, hidden))
            total += Q(1, 2) * product(
                (1 - mu) if value[a] == value[b] else mu for a, b in edges
            )
        ans.append(total)
    assert sum(ans) == 1
    return tuple(ans)


def test_actual_network():
    # Leaf c lies below a reticulation with parents u and v.
    common = [("r", "u"), ("r", "v"), ("u", "a"), ("v", "b"), ("h", "c")]
    tree0 = common + [("u", "h")]
    tree1 = common + [("v", "h")]
    ordinary = [("r", "a"), ("r", "u"), ("u", "b"), ("u", "c")]
    leaves = ["a", "b", "c"]
    rows = validate_library(
        [rooted_tree_emissions(t, leaves) for t in [tree0, tree1, ordinary]]
    )
    certs = [certificate(rows, t) for t in range(3)]
    full = {}
    cases = 0
    # Compare a one-reticulation network to an ordinary tree (unknown r).
    for labels, p in [([0, 1], [Q(0)]), ([0, 1], [Q(1, 10**8)]), ([2], [])]:
        L = 2
        law = {
            word: hmm_word_probability(rows, labels, p, word)
            for word in tuples(range(8), repeat=L)
        }
        assert sum(law.values()) == 1
        qbudget = (L - 1) * sum(p)
        for t, c in enumerate(certs):
            a = sum(prob * score(c, word) for word, prob in law.items())
            assert a == hmm_score(rows, c, labels, p)
            w = Q(labels.count(t), len(labels))
            assert abs(a - w) <= (c["B"] + 1) * qbudget
            assert (c["B"] + 1) * qbudget < Q(1, 4)
            assert (a > Q(1, 4)) == (t in labels)
            cases += 1
        if len(labels) == 2 and p[0] > 0:
            full = {",".join(map(str, word)): str(prob) for word, prob in law.items()}
    data = {
        "emissions": [[str(x) for x in row] for row in rows],
        "reticulation_bound": 1,
        "switch_budget": "1/100000000",
        "block_distribution": full,
    }
    assert data == json.loads(Path(__file__).with_name("example.json").read_text())
    answer = recover_from_distribution(rows, full, 1, Q(1, 10**8))
    assert [v["present"] for v in answer] == [True, True, False]
    for invalid in [{}, {"0,1": "-1", "0,2": "2"}, {"0,8": "1"}]:
        try:
            recover_from_distribution(rows, invalid, 1, 0)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid block accepted")
    return cases


def test_finite_libraries():
    libraries = [
        [[Q(1, 10), Q(9, 10)], [Q(1, 2), Q(1, 2)], [Q(9, 10), Q(1, 10)]],
        [
            [Q(1, 10), Q(2, 10), Q(7, 10)],
            [Q(2, 10), Q(5, 10), Q(3, 10)],
            [Q(7, 10), Q(2, 10), Q(1, 10)],
            [Q(3, 10), Q(3, 10), Q(4, 10)],
        ],
    ]
    cases = 0
    for raw in libraries:
        rows = validate_library(raw)
        M = len(rows)
        certs = [certificate(rows, t) for t in range(M)]
        for t, c in enumerate(certs):
            for label in range(M):
                assert conditional_score(rows, c, [label] * c["L"]) == Q(label == t)
                for word in tuples(range(len(rows[0])), repeat=c["L"]):
                    assert abs(score(c, word)) <= c["B"]
        for r in range(4):
            n = 2**r
            for shift in range(M):
                # Distinct parent assignments can have identical emissions.
                labels = [(j + shift) % M for j in range(n)]
                for p in (
                    [Q(0)] * r,
                    [Q(v + 1, 10**8) for v in range(r)],
                    [Q(1, 5)] * r,
                ):
                    L = M - 1
                    qexact = 1 - product((1 - v) ** max(0, L - 1) for v in p)
                    qbudget = max(0, L - 1) * sum(p)
                    assert qexact <= qbudget
                    for t, c in enumerate(certs):
                        a = hmm_score(rows, c, labels, p)
                        w = Q(labels.count(t), n)
                        assert abs(a - w) <= (c["B"] + 1) * qexact
                        if (c["B"] + 1) * qbudget < Q(1, 2 * n):
                            assert (a > Q(1, 2 * n)) == (t in labels)
                        cases += 1
    return cases


def test_cumulative_xor():
    cases = 0
    for r in range(3):
        for L in range(1, 4):
            states = list(tuples((0, 1), repeat=r))
            for initial in states:
                for flatmask in tuples((0, 1), repeat=r * (L - 1)):
                    masks = [flatmask[k * r : (k + 1) * r] for k in range(L - 1)]
                    s = list(initial)
                    trajectory = [tuple(s)]
                    for mask in masks:
                        s = [a ^ b for a, b in zip(s, mask)]
                        trajectory.append(tuple(s))
                    for i in range(L):
                        parity = tuple(
                            initial[v] ^ (sum(masks[j][v] for j in range(i)) % 2)
                            for v in range(r)
                        )
                        assert trajectory[i] == parity
                    if not any(flatmask):
                        assert all(t == initial for t in trajectory)
                    cases += 1
    return cases


def main():
    results = {
        "actual_RM_target_checks": test_actual_network(),
        "finite_library_target_checks": test_finite_libraries(),
        "cumulative_xor_histories": test_cumulative_xor(),
    }
    print(json.dumps({"status": "passed", **results}, indent=2))


if __name__ == "__main__":
    main()
