#!/usr/bin/env python3
"""Independent exact checks of merger semantics and the model-to-clade bridge.

Fractions are used throughout.  These examples are supplementary checks; the
arbitrary-cardinality statements are proved in Lean.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb


def union(blocks):
    result = 0
    for block in blocks:
        result |= block
    return result


def rate(atoms, b, k):
    return sum((w * x ** (k - 2) * (1 - x) ** (b - k) for w, x in atoms), Q(0))


def merger_choices(forest, active, atoms, holding=Q(0)):
    eligible = tuple(B for B in forest if B & active == B)
    b = len(eligible)
    if b < 2:
        return [(forest, None, Q(1))]
    total = sum((comb(b, k) * rate(atoms, b, k) for k in range(2, b + 1)), Q(0))
    choices = [(forest, None, holding)] if holding else []
    for k in range(2, b + 1):
        weight = (1 - holding) * rate(atoms, b, k) / total
        if not weight:
            continue
        for selected in combinations(eligible, k):
            clade = union(selected)
            nxt = tuple(sorted((set(forest) - set(selected)) | {clade}))
            choices.append((nxt, clade, weight))
    assert sum((w for _, _, w in choices), Q(0)) == 1
    return choices


def ancestral_law(atoms, initial):
    @lru_cache(None)
    def visit(forest):
        if len(forest) == 1:
            return {frozenset(): Q(1)}
        law = defaultdict(Q)
        for nxt, clade, weight in merger_choices(forest, union(forest), atoms):
            for later, p in visit(nxt).items():
                assert clade not in later
                law[later | {clade}] += weight * p
        return dict(law)
    return visit(tuple(sorted(initial)))


def score(clades, a, b):
    mask = (1 << a) | (1 << b)
    return sum(C & mask == mask for C in clades)


def expected(law, a, b):
    return sum((p * score(H, a, b) for H, p in law.items()), Q(0))


def check_law(law, n):
    assert sum(law.values(), Q(0)) == 1
    marginals = defaultdict(Q)
    for H, p in law.items():
        assert p >= 0
        for A, B in combinations(H, 2):
            assert not A & B or A & B in (A, B)
        for C in H:
            marginals[C] += p
    for a, b in combinations(range(n), 2):
        mask = (1 << a) | (1 << b)
        from_marginals = sum((p for C, p in marginals.items() if C & mask == mask), Q(0))
        assert from_marginals == expected(law, a, b)


def balanced_four_taxa(atoms, p, q):
    law = defaultdict(Q)
    for left, right in product((False, True), repeat=2):
        base = (p if left else 1 - p) * (q if right else 1 - q)
        forest = ([3] if left else [1, 2]) + ([12] if right else [4, 8])
        past = ({3} if left else set()) | ({12} if right else set())
        for H, probability in ancestral_law(atoms, forest).items():
            law[H | past] += base * probability
    check_law(law, 4)
    for a, b, c, resolved in [(0, 1, 2, p), (0, 1, 3, p), (2, 3, 0, q), (2, 3, 1, q)]:
        assert expected(law, a, b) - expected(law, a, c) >= resolved
        assert expected(law, a, c) == expected(law, b, c)
    return law


def activation_example():
    law = {(tuple(1 << i for i in range(4)), frozenset()): Q(1)}
    for i, active in enumerate((7, 15, 15)):
        atoms = ((Q(1), Q(i + 1, 4)),)
        nxtlaw = defaultdict(Q)
        for (forest, H), p in law.items():
            for nxt, clade, weight in merger_choices(forest, active, atoms, Q(1, 5)):
                newH = H if clade is None else H | {clade}
                nxtlaw[nxt, frozenset(newH)] += p * weight
        law = dict(nxtlaw)
    clade_law = defaultdict(Q)
    for (_, H), p in law.items():
        clade_law[H] += p
    check_law(clade_law, 4)
    assert expected(clade_law, 0, 1) == expected(clade_law, 0, 2)
    assert expected(clade_law, 0, 2) == expected(clade_law, 1, 2)

    # Token zero represents two descendants, the other tokens one each.
    descendants = (3, 4, 8, 16)
    for H in clade_law:
        expanded = {union(descendants[i] for i in range(4) if C & (1 << i)) for C in H}
        past = {1, 2, 3, 4, 8, 16}
        assert score(H, 0, 1) == score(expanded | past, 0, 2)
        assert score(H, 0, 2) == score(expanded | past, 0, 3)


def main():
    atoms_list = [((Q(1), Q(0)),), ((Q(1), Q(1)),),
                  ((Q(1), Q(2, 5)),), ((Q(2, 3), Q(0)), (Q(1, 3), Q(4, 5)))]
    examples = 0
    for atoms in atoms_list:
        mass = sum((w for w, _ in atoms), Q(0))
        for b in range(2, 11):
            tagged = sum((comb(b - 2, k - 2) * rate(atoms, b, k)
                          for k in range(2, b + 1)), Q(0))
            assert tagged == mass
        for p, q in ((Q(1, 3), Q(2, 5)), (Q(4, 5), Q(1, 7))):
            balanced_four_taxa(atoms, p, q)
            examples += 1
    activation_example()
    print(f"PASS: {examples} exact four-taxon Lambda laws; tagged-pair rates for 2..10 blocks;")
    print("      dormant-lineage activation; unequal descendant blocks; clade-marginal identities.")


if __name__ == '__main__':
    main()
