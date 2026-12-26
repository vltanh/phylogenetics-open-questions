"""Independent brute-force checks for distortion and the fixed-weight objective."""

from fractions import Fraction as Q
from itertools import product

from distortion_weights import (
    attach_outgroup,
    column_distortion,
    encode,
    leaf_names,
    profile_weights,
    step_count,
    weighted_excess,
)


def exhaustive_steps(tree, zero, one):
    edges, fixed, flexible = [], {}, []

    def visit(node, parent):
        vertex = len(fixed) + len(flexible)
        if isinstance(node, str) and node in zero | one:
            fixed[vertex] = int(node in one)
        else:
            flexible.append(vertex)
        if parent is not None:
            edges.append((parent, vertex))
        if not isinstance(node, str):
            for child in node:
                visit(child, vertex)

    visit(tree, None)
    return min(
        sum(colors[u] != colors[v] for u, v in edges)
        for assignment in product((0, 1), repeat=len(flexible))
        for colors in (fixed | dict(zip(flexible, assignment, strict=True)),)
    )


def prune(tree, observed):
    if isinstance(tree, str):
        return tree if tree in observed else None
    children = tuple(retained for child in tree
                     if (retained := prune(child, observed)) is not None)
    if not children:
        return None
    return children[0] if len(children) == 1 else children


def test_steps():
    trees = (
        ("a", "b", ("c", "d", "e")),
        (("a", "b"), ("c", ("d", "e"))),
        tuple("abcde"),
    )
    checked = 0
    for tree in trees:
        for states in product((None, 0, 1), repeat=5):
            zero = frozenset(name for name, state in zip("abcde", states) if state == 0)
            one = frozenset(name for name, state in zip("abcde", states) if state == 1)
            result = step_count(tree, zero, one)
            assert result == exhaustive_steps(tree, zero, one)
            pruned = prune(tree, zero | one)
            assert result == (step_count(pruned, zero, one) if pruned else 0)
            assert int(bool(zero and one)) <= result <= min(len(zero), len(one))
            checked += 1
    print(f"Scoring and pruning agree with exhaustive assignments in {checked} cases.")


def test_weights_and_witness():
    source = (tuple("abc"), tuple("def"))
    mild = (tuple("ab"), tuple("de"), tuple("cf"))
    severe = (tuple("ad"), tuple("be"), tuple("cf"))
    fragment = tuple("acd")
    column, = encode(source, 0)
    assert column_distortion(column, mild, leaf_names(mild)) == Q(1, 2)
    assert column_distortion(column, severe, leaf_names(severe)) == 1
    assert column_distortion(column, fragment, leaf_names(fragment)) is None
    assert len(encode(source, 0)) + len(encode(mild, 1)) == 4
    assert len(encode(source, 0)) + len(encode(severe, 2)) == 4
    profile = (source, mild, severe, fragment)
    for theta in (Q(0), Q(1, 3), Q(1, 2), Q(9, 10)):
        weights, summary = profile_weights(profile, theta)
        assert weights[0].value == 1 - theta * Q(3, 4)
        assert summary[0, 1] == (Q(1, 2), 1)
        assert summary[0, 2] == (Q(1), 1)
        assert summary[0, 3] == (None, 0)
        candidates = (source, mild, severe, tuple("abcdef"))
        unweighted, _ = profile_weights(profile, 0)
        weighted_optimum = min(candidates, key=lambda tree: weighted_excess(tree, weights))
        smallest_h = min(weighted_excess(tree, unweighted) for tree in candidates)
        assert (1 - theta) * weighted_excess(weighted_optimum, unweighted) <= smallest_h
        for tree in candidates:
            ordinary = weighted_excess(tree, unweighted)
            weighted = weighted_excess(tree, weights)
            assert (1 - theta) * ordinary <= weighted <= ordinary

    rooted = attach_outgroup((("a", "b"), ("c", "d")), "out")
    assert len(encode(rooted, 0)) == 2
    weights, summary = profile_weights((source, fragment))
    assert weights[0].value == 1 and summary[0, 1] == (None, 0)
    compatible, _ = profile_weights((source, source, fragment))
    assert weighted_excess(source, compatible) == 0
    assert weighted_excess(severe, compatible) > 0
    print("RF-tied examples have loss 1/2 and 1, with source weight 5/8 at theta = 1/2.")


if __name__ == "__main__":
    test_steps()
    test_weights_and_witness()
