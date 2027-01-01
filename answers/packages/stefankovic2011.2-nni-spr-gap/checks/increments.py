"""Compare exact JC site laws, comb projections and a uniform Metropolis proposal."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from split_certificate import (
    CORE, MODE, clusters, core_score, from_core, labelled_rooted_trees,
    leaves, repair_clade,
)
from verify import heat_bath


def check_laws(tree):
    """Use integer numerators over denominator 80 per branch, conditional on anchor 0."""
    sides = tuple(leaves(t) for t in clusters(tree))
    assert len(set(sides)) == 7 and min(sides) > 0
    weight = {s: (80 - 3*r, r, r, r) for r, s in enumerate(sides, 1)}
    observed = Counter()
    # Independent increments on oriented split columns.
    jumps = [[sum(t << (2*(j-1)) for j in range(1, 5) if s & (1 << j))
              for t in range(4)] for s in sides]
    for z in product(range(4), repeat=7):
        v = 0
        for i, t in enumerate(z):
            v ^= jumps[i][t]
        observed[v] += prod(weight[s][t] for s, t in zip(sides, z))
    assert sum(observed.values()) == 80**7

    # Sum over explicit internal letters, including the first vertex adjacent to the anchor.
    def message(node, parent, labels):
        w = weight[leaves(node)]
        if isinstance(node, int):
            return w[parent ^ labels[node - 1]]
        left, right = node
        return sum(w[parent ^ letter] * message(left, letter, labels)
                   * message(right, letter, labels) for letter in range(4))

    for labels in product(range(4), repeat=4):
        v = sum(t << (2*i) for i, t in enumerate(labels))
        assert observed[v] == message(tree, 0, labels)


def check_projection(tree, comb):
    before = {leaves(t) for t in clusters(tree)}
    targets = [t for t in clusters(comb) if isinstance(t, tuple) and leaves(t) not in before]
    if not targets:
        return
    child, leaf = min(targets, key=lambda t: leaves(t).bit_count())
    a, b = leaves(leaf), leaves(child)
    assert a.bit_count() == 1 and a in before and b in before
    after = {leaves(t) for t in clusters(repair_clade(tree, comb))}
    assert (a | b) in after
    discarded = {s for s in before if not s & ~b}
    assert discarded == {s for s in after if not s & ~b}
    # Erasing B makes precisely the pair of columns of the suppressed path coincide.
    retained = Counter(s & ~b for s in before - discarded)
    assert sorted(v for v in retained.values() if v != 1) == [2]
    assert retained[a] == 1
    restored = after - discarded - {a}
    assert {s & ~b for s in restored} == retained.keys()
    assert len(restored) == len(retained)
    assert all(s & (a | b) in (0, a | b) for s in restored)
    assert all(leaves(t) in after for t in clusters(child))


def check_proposal():
    weights = {x: Fraction(7)**(14 - core_score(x)) for x in CORE}
    offer = heat_bath(dict.fromkeys(CORE, Fraction(1)))
    transition = {}
    for x in CORE:
        assert sum(offer[x].values()) == 1
        if x != MODE:
            assert any(offer[x][y] >= Fraction(1, 8*5**2)
                       and core_score(y) < core_score(x) for y in CORE)
        row = {y: offer[x][y] * min(1, weights[y]/weights[x]) for y in CORE}
        row[x] += 1 - sum(row.values())
        assert sum(row.values()) == 1 and min(row.values()) >= 0
        transition[x] = row
    for x in CORE:
        for y in CORE:
            assert offer[x][y] == offer[y][x]
            assert weights[x]*transition[x][y] == weights[y]*transition[y][x]


if __name__ == "__main__":
    for state in CORE:
        check_laws(from_core(state))
    comb = 2
    for n in range(6, 9):
        comb = (comb, n - 1)
        for candidate in labelled_rooted_trees(n - 1):
            check_projection(candidate, comb)
    check_proposal()
    print("JC assignments, comb projections and Metropolis proposal passed.")
