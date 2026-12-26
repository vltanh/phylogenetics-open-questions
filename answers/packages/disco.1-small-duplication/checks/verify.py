from collections import Counter
from itertools import combinations
from math import exp, expm1, log1p


def histories(forest):
    """Yield one terminal tree per ranked Kingman history."""
    if len(forest) == 1:
        yield forest[0]
        return
    for i, j in combinations(range(len(forest)), 2):
        remaining = [node for k, node in enumerate(forest) if k not in (i, j)]
        yield from histories([(forest[i], forest[j]), *remaining])


def leaves(tree):
    if isinstance(tree, str):
        return {tree}
    return leaves(tree[0]) | leaves(tree[1])


def tag(tree):
    if isinstance(tree, str):
        return tree
    left, right = tree
    left_leaves, right_leaves = leaves(left), leaves(right)
    duplication = ("a" in left_leaves and bool({"A", "B"} & right_leaves)) or (
        "a" in right_leaves and bool({"A", "B"} & left_leaves)
    )
    return tag(left), tag(right), duplication


def prune(tree, detach_left_on_tie):
    if isinstance(tree, str):
        return tree, []
    left, left_detached = prune(tree[0], detach_left_on_tie)
    right, right_detached = prune(tree[1], detach_left_on_tie)
    detached = left_detached + right_detached
    if not tree[2]:
        return (left, right), detached
    left_size, right_size = len(leaves(left)), len(leaves(right))
    if left_size < right_size or left_size == right_size and detach_left_on_tie:
        return right, detached + [left]
    return left, detached + [right]


def suppress_daughter(tree):
    if isinstance(tree, str):
        return None if tree == "a" else tree
    left, right = map(suppress_daughter, tree)
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def quartet(tree):
    """Tree must contain one gene per species."""
    for child in tree:
        labels = leaves(child)
        if len(labels) == 2:
            left = "".join(sorted(label.upper() for label in labels))
            right = "".join(sorted(set("ABCD") - set(left)))
            return "|".join(sorted((left, right)))
    large_child = next(child for child in tree if not isinstance(child, str))
    return quartet(large_child)


def test_five_copy_witness():
    all_histories = list(histories(list("AaBCD")))
    assert len(all_histories) == 180
    mother = Counter(quartet(suppress_daughter(tree)) for tree in all_histories)
    assert mother == {"AB|CD": 60, "AC|BD": 60, "AD|BC": 60}
    assert Counter(quartet(tree) for tree in histories(list("ABCD"))) == {
        "AB|CD": 6, "AC|BD": 6, "AD|BC": 6
    }
    for detach_left_on_tie in (False, True):
        selected = Counter()
        for tree in all_histories:
            remaining, detached = prune(tag(tree), detach_left_on_tie)
            fragments = [remaining, *detached]
            assert sum(len(leaves(piece)) for piece in fragments) == 5
            assert set.union(*(leaves(piece) for piece in fragments)) == set("AaBCD")
            for piece in fragments:
                gene_copies = leaves(piece)
                species = {label.upper() for label in gene_copies}
                assert len(species) == len(gene_copies)
                if species == set("ABCD"):
                    assert gene_copies == set("ABCD")
                    selected[quartet(piece)] += 1
        assert selected == {"AB|CD": 13, "AC|BD": 8, "AD|BC": 8}


def test_rate_formula():
    """Check the analytic threshold against the explicit margin at sample inputs."""
    for total_length, height, shortest in ((5, 2, 0.2), (12, 3, 1.1)):
        for loss in (0, 0.01, 0.5):
            intact_gap = exp(-loss * total_length) * -expm1(-shortest)
            threshold = log1p(intact_gap) / (total_length + height)
            assert threshold > 0
            for ratio in (0, 0.5, 0.99, 1.01, 2):
                duplication = ratio * threshold
                margin = (
                    exp(-duplication * total_length) * (1 + intact_gap)
                    - exp(duplication * height)
                )
                assert (margin > 0) == (ratio < 1)
                yule_mean = exp(duplication * height)
                assert 2 * yule_mean**2 - yule_mean >= yule_mean**2


if __name__ == "__main__":
    test_five_copy_witness()
    test_rate_formula()
    print("180 ranked histories, both pruning ties, and rate formulas checked")
