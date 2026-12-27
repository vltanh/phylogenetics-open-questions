"""Check synthetic likelihoods by renewal compositions and direct marginalization."""

from fractions import Fraction as Q
from itertools import product

import verify as subject


def allocations(total, size):
    for values in product(range(total + 1), repeat=size):
        if sum(values) == total:
            yield values


def likelihood(first, second, p):
    weight = Q(1, 2) ** (1 + len(first))
    for x in first:
        weight *= p[x]
    total = Q(0)
    for sizes in allocations(len(second), len(first) + 1):
        immigrant = second[:sizes[0]]
        term = Q(2, 3) * Q(1, 3) ** len(immigrant)
        for y in immigrant:
            term *= p[y]
        offset = len(immigrant)
        for x, size in zip(first, sizes[1:]):
            if size == 0:
                term *= Q(2, 3)
            else:
                block = second[offset:offset+size]
                y, *later = block
                survives = Q(1, 4) * (Q(2, 3) * (x == y) + Q(1, 3) * p[y])
                dies_with_descendants = Q(1, 12) * p[y]
                term *= (survives + dies_with_descendants) * Q(2, 3) * Q(1, 3) ** len(later)
                for z in later:
                    term *= p[z]
            offset += size
        total += term
    return weight * total


words = tuple(word for n in range(5) for word in product((0, 1), repeat=n))
for p in [(Q(2, 7), Q(5, 7)), (Q(2, 11), Q(9, 11)), (Q(1, 5), Q(1, 7))]:
    for first, second in product(words, repeat=2):
        got = subject.evaluate(subject.tkf_word_pair(first, second), p)
        assert got == likelihood(first, second, p), (first, second, p, got)

weights = (Q(1, 9), Q(2, 9), Q(1, 3), Q(1, 3))
q0 = Q(1, 3)
ratios = (Q(1, 5), q0, Q(5, 13), Q(7, 9))
profiles = tuple((x, 1-x) for x in (Q(1, 7), Q(4, 9), Q(6, 11), Q(8, 9)))
background = (Q(10, 13), Q(3, 13))
design = [[w * (1-q0) * (1-q) * sum(q0**j * q**(s-j) for j in range(s+1))
           for w, q in zip(weights, ratios)] for s in range(len(ratios))]
for letter in (0, 1):
    summary = []
    for s in range(len(ratios)):
        mass = Q(0)
        for prefix in product((0, 1), repeat=s):
            word = prefix + (letter,)
            for w, q, profile in zip(weights, ratios, profiles):
                for j in range(s+1):
                    term = w * (1-q0) * q0**j * (1-q) * q**(s-j)
                    for x in word[:j]:
                        term *= background[x]
                    for x in word[j:]:
                        term *= profile[x]
                    mass += term
        summary.append(mass)
    assert summary == [sum(row[c] * profiles[c][letter] for c in range(len(row))) for row in design]
    assert subject.solve(design, summary) == [p[letter] for p in profiles]
print("Exact renewal-composition likelihoods and independent one-site marginalization passed")
