"""Check the unrooted profile in Lafond and Scornavacca, CPM 2017, Fig. 2."""

from collections import Counter
from functools import cache
from itertools import combinations

TAXA = frozenset("abcdefgh")
COMMON = frozenset("acef")
INPUTS = [
    (("c", "d"), ("g", ("b", "h")), ("f", ("a", "e"))),
    ((("c", "f"), "e"), "d", ("a", ("g", ("b", "h")))),
    (("h", ("d", "g")), ("a", "b"), ("e", ("c", "f"))),
    ((("d", "g"), "h"), "c", ("b", ("f", ("a", "e")))),
]


def clades(tree):
    if isinstance(tree, str):
        return {frozenset(tree)}
    children = set().union(*(clades(t) for t in tree))
    return children | {frozenset().union(*children)}


def splits(tree):
    """Represent each nontrivial split by its shore away from h."""
    return frozenset(
        s if "h" not in s else TAXA - s
        for s in clades(tree)
        if 2 <= len(s) <= len(TAXA) - 2
    )


@cache
def rooted(labels):
    """The first child contains the least label, removing sibling symmetry."""
    if len(labels) == 1:
        return [min(labels)]
    trees = []
    for k in range(len(labels) - 1):
        for subset in combinations(sorted(labels - {min(labels)}), k):
            left = frozenset(subset) | {min(labels)}
            trees.extend((a, b) for a in rooted(left) for b in rooted(labels - left))
    return trees


def profile(edges):
    """Return the partner of the least taxon, or None for a star."""
    for a, b, c, d in combinations(sorted(TAXA), 4):
        for partner in (b, c, d):
            left = {a, partner}
            right = {a, b, c, d} - left
            if any((left <= s and not right & s) or (right <= s and not left & s)
                   for s in edges):
                yield partner
                break
        else:
            yield None


def main():
    inputs = [list(profile(splits(t))) for t in INPUTS]
    assert all(p[0] == "b" and None not in p for p in inputs)
    votes = [Counter(rows) for rows in zip(*inputs)]

    def score(edges):
        return sum(v[j] for v, j in zip(votes, profile(edges), strict=True))

    scores = {}
    for tree in rooted(TAXA - {"h"}):
        edges = splits(("h", tree))
        assert len(edges) == 5 and edges not in scores
        scores[edges] = score(edges)
    assert len(scores) == 10395
    best = max(scores.values())
    opts = [s for s, value in scores.items() if value == best]
    assert best == 180 and len(opts) == 9
    assert max(v for v in scores.values() if v < best) == 176
    assert max(v for s, v in scores.items() if COMMON not in s) == 176
    assert set.intersection(*map(set, opts)) == {COMMON}
    assert all(next(profile(s)) == "c" for s in opts)
    # Every binary refinement of a maximizing tree must maximize the score.
    # Contractions of binary optima cover all unresolved maximizers.
    for edges in opts:
        for k in range(len(edges)):
            for subset in combinations(edges, k):
                if score(subset) == best:
                    assert COMMON in subset
    print("Quartet fit gives 180, or at most 176 without acef|bdgh.")


if __name__ == "__main__":
    main()
