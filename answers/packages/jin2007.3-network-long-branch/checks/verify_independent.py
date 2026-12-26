"""Check abstract finite-state quartet laws using copy forests and multinomial counts."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

from quartet import (BASE, FALSE, TIPS, TRUE, add_transfer, class_mass, equal_input,
                     linked_gap, switch)


def leaf_partitions(edges):
    masses = Counter()
    vertices = {v for u, w, _ in edges for v in (u, w)}
    for flags in product((False, True), repeat=len(edges)):
        weight = prod(rho if copy else 1 - rho for copy, (_, _, rho)
                      in zip(flags, edges, strict=True))
        if not weight:
            continue
        parent = {v: v for v in vertices}

        def component(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for copy, (u, v, _) in zip(flags, edges, strict=True):
            if copy:
                parent[component(u)] = component(v)
        groups = {}
        for i, tip in enumerate(TIPS):
            groups.setdefault(component(tip), []).append(i)
        partition = tuple(sorted(tuple(block) for block in groups.values()))
        masses[partition] += weight
    assert sum(masses.values()) == 1
    return masses


def leaf_law(edges, k):
    partitions = leaf_partitions(edges)
    return {obs: sum(weight * Fraction(1, k ** len(blocks))
                     for blocks, weight in partitions.items()
                     if all(all(obs[i] == obs[block[0]] for i in block) for block in blocks))
            for obs in product(range(k), repeat=len(TIPS))}


def multinomial_gap(mass, length):
    gap = 0
    for neutral in range(length + 1):
        for q0 in range(length - neutral + 1):
            remaining = length - neutral - q0
            for q1 in range(remaining + 1):
                q2 = remaining - q1
                multiplicity = comb(length, neutral) * comb(length - neutral, q0) * comb(remaining, q1)
                probability = (mass[None] ** neutral * mass[BASE] ** q0
                               * mass[TRUE] ** q1 * mass[FALSE] ** q2)
                gap += multiplicity * probability * (max(q0, q2) - max(q0, q1))
    return gap


def check():
    laws = []
    for donor, recipient in (("C", "A"), ("D", "A"), ("B", "A")):
        network = add_transfer(donor, recipient)
        for lateral in (False, True):
            tree = switch(network, lateral)
            for k in (2, 3, 4, 5):
                estimate = leaf_law(tree, k)
                assert estimate == equal_input(tree, k)
                laws.append(class_mass(estimate))

    laws.extend({None: 1 - Fraction(a+b+c, 12), BASE: Fraction(a, 12),
                 TRUE: Fraction(b, 12), FALSE: Fraction(c, 12)}
                for a, b, c in ((9, 1, 2), (0, 0, 12), (1, 1, 2), (11, 0, 1), (0, 3, 3)))
    for mass in laws:
        for length in range(1, 9):
            actual = multinomial_gap(mass, length)
            assert actual == linked_gap(mass, length)
            if mass[FALSE] > mass[TRUE]:
                lower = length * (mass[FALSE] - mass[TRUE]) * (mass[TRUE]+mass[FALSE]) ** (length - 1)
                assert actual >= lower > 0
    print("PASS: independent finite-alphabet copy-forest laws and multinomial block score gaps")


if __name__ == "__main__":
    check()
