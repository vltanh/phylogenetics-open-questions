#!/usr/bin/env python3
"""Independent restriction-and-reranking checks of the exact node formula."""

from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from balanced_star import balanced_distances, combine_loci, leaves


@lru_cache(None)
def trees(tips):
    if len(tips) == 1:
        return (tips[0],)
    out = []
    for size in range(len(tips)):
        for extra in combinations(tips[1:], size):
            a = (tips[0],) + extra
            b = tuple(x for x in tips if x not in a)
            if not b:
                continue
            for x in trees(a):
                for y in trees(b):
                    out.append((x, y))
    return tuple(out)


def restrict(t, keep):
    if isinstance(t, str):
        return t if t in keep else None
    a, b = restrict(t[0], keep), restrict(t[1], keep)
    if a is None:
        return b
    if b is None:
        return a
    return a, b


def pair_depth(t, a, b):
    if isinstance(t, str):
        return 0
    for child in t:
        x = leaves(child)
        if a in x and b in x:
            return 1 + pair_depth(child, a, b)
    return 0


def brute(t, species):
    labels = sorted(set(species.values()))
    choices = [[x for x in species if species[x] == s] for s in labels]
    out = {p: Fraction(0) for p in combinations(labels, 2)}
    count = 0
    for selection in product(*choices):
        selected = dict(zip(labels, selection))
        r = restrict(t, set(selection))
        for a, b in out:
            out[a, b] += 2 * len(labels) - 2 * pair_depth(r, selected[a], selected[b])
        count += 1
    return {p: x / count for p, x in out.items()}


def main():
    profiles = [(2, 1, 1), (2, 2, 1), (2, 2, 2), (3, 2, 1),
                (2, 1, 1, 1, 1), (3, 3), (1, 1, 1, 1)]
    checks = 0
    matrices = 0
    for profile in profiles:
        species = {}
        for s, n in enumerate(profile):
            for i in range(n):
                species[f"{s}:{i}"] = f"S{s}"
        for t in trees(tuple(species)):
            actual, expected = balanced_distances(t, species), brute(t, species)
            assert actual == expected, (profile, t, actual, expected)
            for d in actual.values():
                assert 4 <= d <= 2 * len(profile)
                checks += 1
            matrices += 1
    # These examples rule out a scalar plus common offset applied to ordinary STAR.
    t1 = (("a1", "a2"), ("b", "c"))
    t2 = ((("a1", "b"), "a2"), "c")
    sp = {"a1": "A", "a2": "A", "b": "B", "c": "C"}
    d1, d2 = balanced_distances(t1, sp), balanced_distances(t2, sp)
    assert (d1["A", "B"], d1["B", "C"], d2["A", "B"]) == (6, 4, 4)
    assert (sum(8 - 2 * pair_depth(t1, a, "b") for a in ["a1", "a2"]) / 2,
            8 - 2 * pair_depth(t1, "b", "c"),
            sum(8 - 2 * pair_depth(t2, a, "b") for a in ["a1", "a2"]) / 2) == (8, 6, 5)
    combined, effective = combine_loci([
        dict(tree=t1, species=sp, weight="1"),
        dict(tree=t2, species=sp, weight="1")])
    assert combined == {("A", "B"): 5, ("A", "C"): 6, ("B", "C"): 5}
    assert effective == 2
    print(f"PASS: {matrices} complete matrices, {checks} exact pair comparisons; "
          "binary pruning, two-species boundary, affine obstruction and weighted CLI.")


if __name__ == "__main__":
    main()
