"""Check signed extremity matching and exhaustive fixed-tree labellings."""

from itertools import permutations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from breakpoint_tree import contract, solve

QUARTET = ((0, 4), (1, 4), (4, 5), (2, 5), (3, 5))


def matching(order, circle):
    traversal = []
    for symbol in order:
        marker = abs(symbol)
        traversal.extend(((marker, "tail"), (marker, "head")) if symbol > 0
                         else ((marker, "head"), (marker, "tail")))
    edges = {frozenset((traversal[i], traversal[i + 1])) for i in range(1, len(traversal) - 1, 2)}
    if circle:
        edges.add(frozenset((traversal[-1], traversal[0])))
    return edges


def signed_words(markers):
    for perm in permutations(markers):
        for orientations in product((-1, 1), repeat=len(markers)):
            yield tuple(a * b for a, b in zip(perm, orientations))


def span_score(tree, matches):
    return sum(len(matches[x] - matches[y]) for x, y in tree)


def verify_local_operations():
    for m in (2, 3):
        states = tuple(signed_words(range(1, m + 1)))
        for circular in (False, True):
            for first, second in product(states, repeat=2):
                original = len(matching(first, circular) - matching(second, circular))
                for j in range(1, m + 1):
                    left = tuple(v for v in first if abs(v) != j)
                    right = tuple(v for v in second if abs(v) != j)
                    assert len(matching(left, circular) - matching(right, circular)) <= original
                forward = contract({0: first, 1: second}, circular)
                assert all(matching(forward.expand(forward.words[v]), circular) == matching(w, circular)
                           for v, w in enumerate((first, second)))
                assert len(matching(forward.words[0], circular) - matching(forward.words[1], circular)) == original


def verify_tree_optima():
    rng = random.Random(1768)
    topology = (
        QUARTET,
        ((0, 4), (1, 4), (2, 4), (3, 4)),
        ((0, 4), (1, 4), (4, 6), (6, 5), (2, 5), (3, 5)),
    )
    for circular, tree in product((False, True), topology):
        markers = (4, 11, 29) if len(tree) < 6 else (7, 30)
        tabulated = [(w, matching(w, circular)) for w in signed_words(markers)]
        # Reversal and rotation variants deduplicate by the independently constructed matching.
        choices = {frozenset(edges) for _, edges in tabulated}
        internal = sorted({v for e in tree for v in e} - set(range(4)))
        for _ in range(8):
            leaves = {v: rng.choice(tabulated)[0] for v in range(4)}
            known = {v: matching(w, circular) for v, w in leaves.items()}
            exact = min(span_score(tree, known | dict(zip(internal, fill)))
                        for fill in product(choices, repeat=len(internal)))
            solution = solve(tree, leaves, circular, exact)
            assert solution.score == exact
            assert solution.labels | leaves == solution.labels
            observed = {v: matching(w, circular) for v, w in solution.labels.items()}
            assert span_score(tree, observed) == exact
            assert solve(tree, leaves, circular, exact - 1) is None
    assert solve([], {0: (-3,)}, True).score == 0
    assert solve([(0, 1)], {0: (1, 2), 1: (1, -2)}, True).score == 2


def verify_quartet_attachment():
    leaves = {0: (1, 2, 3), 1: (1, 2, 3), 2: (1, 2, -3), 3: (1, -2, 3)}
    known = {v: matching(w, True) for v, w in leaves.items()}
    choices = {frozenset(matching(w, True)) for w in signed_words((1, 2, 3))}
    pendant = tuple((a, b) for a, b in QUARTET if (a, b) != (4, 5))
    scores = []
    for left, right in product(choices, repeat=2):
        labels = known | {4: left, 5: right}
        scores.append((span_score(pendant, labels), span_score(QUARTET, labels)))
    assert min(a for a, _ in scores) == 3
    assert min(b for a, b in scores if a == 3) == 5
    assert min(b for _, b in scores) == 4
    assert solve(QUARTET, leaves, True).score == 4


if __name__ == "__main__":
    verify_local_operations()
    verify_tree_optima()
    verify_quartet_attachment()
    print("Independent extremity matchings, whole-tree optima, and quartet objective check passed")
