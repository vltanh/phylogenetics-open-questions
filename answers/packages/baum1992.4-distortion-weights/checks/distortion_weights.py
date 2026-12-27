"""Fixed Baum–Ragan weights from shared-taxon binary parsimony distortion."""

from dataclasses import dataclass
from fractions import Fraction
from math import inf


@dataclass(frozen=True)
class Column:
    source: int
    one: frozenset
    zero: frozenset


@dataclass(frozen=True)
class Weight:
    column: Column
    comparisons: tuple
    value: Fraction


def leaf_names(tree):
    names = set()

    def visit(node):
        if isinstance(node, str):
            if node in names:
                raise ValueError(f"Duplicate leaf label {node!r}")
            names.add(node)
            return
        if not isinstance(node, tuple) or len(node) < 2:
            raise ValueError("An internal node must have at least two children")
        for child in node:
            visit(child)

    visit(tree)
    return frozenset(names)


def encode(tree, source_index):
    """Encode nontrivial unrooted splits, deduplicating across a degree-two root."""
    taxa = leaf_names(tree)
    seen = set()
    columns = []

    def visit(node):
        if isinstance(node, str):
            return frozenset((node,))
        leaves = frozenset().union(*(visit(child) for child in node))
        outside = taxa - leaves
        if min(len(leaves), len(outside)) > 1:
            split = frozenset((leaves, outside))
            if split not in seen:
                seen.add(split)
                columns.append(Column(source_index, leaves, outside))
        return leaves

    visit(tree)
    return columns


def attach_outgroup(tree, name):
    """Adjoin the same outgroup at the root of each rooted input."""
    if name in leaf_names(tree):
        raise ValueError("The artificial outgroup label already occurs")
    if isinstance(tree, str):
        raise ValueError("Expected a rooted tree with at least two leaves")
    return (*tree, name)


def step_count(tree, zero, one):
    """Two-state conditional costs with free unobserved leaf states."""
    def costs(node):
        if isinstance(node, str):
            return (inf if node in one else 0, inf if node in zero else 0)
        cost_zero, cost_one = 0, 0
        for child in node:
            child_zero, child_one = costs(child)
            cost_zero += min(child_zero, child_one + 1)
            cost_one += min(child_one, child_zero + 1)
        return cost_zero, cost_one

    return int(min(costs(tree)))


def column_distortion(column, target, target_leaves):
    g = min(len(column.zero & target_leaves), len(column.one & target_leaves))
    if g <= 1:
        return None
    steps = step_count(target, column.zero, column.one)
    return Fraction(steps - 1, g - 1)


def profile_weights(trees, theta=Fraction(1, 2)):
    """Return fixed weights and (mean, count) for each directed pair."""
    theta = Fraction(theta)
    if not 0 <= theta < 1:
        raise ValueError("theta must lie in [0,1)")
    trees = tuple(trees)
    if not trees:
        raise ValueError("Expected at least one source tree")
    target_leaves = tuple(leaf_names(tree) for tree in trees)
    if any(len(names) < 2 for names in target_leaves):
        raise ValueError("Every source tree must contain at least two taxa")
    pair_losses = {
        (source, target): []
        for source in range(len(trees))
        for target in range(len(trees))
        if source != target
    }
    weights = []
    for source, tree in enumerate(trees):
        for column in encode(tree, source):
            observations = []
            for target, other in enumerate(trees):
                if target == source:
                    continue
                loss = column_distortion(column, other, target_leaves[target])
                if loss is not None:
                    observations.append((target, loss))
                    pair_losses[source, target].append(loss)
            average = (sum(loss for _, loss in observations) / len(observations)
                       if observations else 0)
            weights.append(Weight(column, tuple(observations), 1 - theta * average))

    summary = {
        pair: (sum(losses) / len(losses) if losses else None, len(losses))
        for pair, losses in pair_losses.items()
    }
    return weights, summary


def weighted_excess(candidate, weights):
    """Score a candidate on the union of the original source leaves."""
    return sum(weight.value * (
        step_count(candidate, weight.column.zero, weight.column.one) - 1
    ) for weight in weights)
