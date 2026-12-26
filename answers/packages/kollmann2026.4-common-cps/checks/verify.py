"""Verify both counterexamples and the role of strict effectiveness."""

from itertools import combinations

from network import (apply, arcs, common_minimal, min_reductions, normal_witness,
                     spine, syntactic_cps)


def check_counterexample(net, target, expected_prefixes):
    net.check_tree_child()
    assert target.tree_key() in {tree.tree_key() for tree in net.restrictions(target.leaves)}
    sequences = min_reductions(net)
    assert sequences and all(syntactic_cps(seq) for seq in sequences)
    assert all(len(seq) == len(net.leaves) + len(net.reticulations) - 1 for seq in sequences)
    assert all(len(apply(target, seq).leaves) > 1 for seq in sequences)
    assert common_minimal(net, target) is None
    r = len(net.reticulations)
    assert {seq[:r] for seq in sequences} == expected_prefixes
    assert all(apply(target, prefix) == target for prefix in expected_prefixes)
    assert all(next(apply(net, prefix).restrictions(target.leaves)).tree_key()
               != target.tree_key() for prefix in expected_prefixes)
    # Prepending target picks is legal if no-op network pairs are allowed.
    prefix = min_reductions(target)[0]
    suffix = min_reductions(apply(net, prefix))[0]
    assert syntactic_cps(prefix + suffix)
    assert len(apply(net, prefix + suffix).leaves) == 1
    assert len(apply(target, prefix + suffix).leaves) == 1
    return len(sequences)


def check_normal_single():
    net = arcs("root", {"root": ["p", "q"], "p": ["r", "a"], "q": ["r", "b"],
                       "r": ["v"], "v": ["c", "d"]})
    net.check_tree_child()
    assert net.normal() and len(net.reticulations) == 1
    tests = 0
    for size in range(2, len(net.leaves) + 1):
        for subset in combinations(net.leaves, size):
            for target in net.restrictions(frozenset(subset)):
                seq = common_minimal(net, target)
                assert seq is not None and syntactic_cps(seq)
                assert seq in min_reductions(net)
                assert len(apply(target, seq).leaves) == 1
                tests += 1
    return tests


def main():
    net, target = spine(3)
    spine_sequences = check_counterexample(net, target, {(("x", "y"),)})
    net, target = normal_witness()
    assert net.normal()
    normal_sequences = check_counterexample(net, target, {
        (("x1", "y1"), ("x2", "y1")), (("x1", "y1"), ("x2", "y2")),
        (("x2", "y2"), ("x1", "y1")), (("x2", "y2"), ("x1", "y2")),
    })
    for size in range(4, 13):
        net, target = spine(size)
        net.check_tree_child()
        assert net.pairs == (("x", "y"),)
        assert target.tree_key() in {tree.tree_key() for tree in net.restrictions(target.leaves)}
        assert common_minimal(net, target) is None
    print(f"{spine_sequences} and {normal_sequences} minimal witness sequences, "
          f"10 spine sizes, and {check_normal_single()} positive one-reticulation cases")


if __name__ == "__main__":
    main()
