"""Verify the seven-vertex orders by critical pairs and the binary cubic by a face table."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def columns(parents):
    records = set()
    for state in product(range(2), repeat=len(parents) + 1):
        transitions = Counter((state[parent], state[child])
                              for child, parent in enumerate(parents, 1))
        records.add(tuple(transitions[p] for p in product(range(2), repeat=2)))
    return sorted(records)


def check_buchberger(parents, weights):
    grades = columns(parents)
    assert len(grades) == len(weights)
    minima = {}
    all_pairs = list(combinations_with_replacement(range(len(grades)), 2))
    for left, right in all_pairs:
        grade = tuple(a + b for a, b in zip(grades[left], grades[right]))
        w = weights[left] + weights[right]
        minima.setdefault(grade, []).append((w, (left, right)))
    minimum = {}
    for choices in minima.values():
        choices.sort()
        assert len(choices) == 1 or choices[0][0] < choices[1][0]
        minimum.update({pair: choices[0][1] for _, pair in choices[1:]})

    def replace(exponents, before, after):
        return tuple(sorted((list((exponents - Counter(before)).elements())) + list(after)))

    @cache
    def normal_form(monomial):
        for lead in combinations(monomial, 2):
            if lead in minimum:
                return normal_form(replace(Counter(monomial), lead, minimum[lead]))
        return monomial

    for left, right in combinations(minimum, 2):
        p, q = Counter(left), Counter(right)
        if not (p & q):
            continue
        join = p | q
        assert normal_form(replace(join, left, minimum[left])) == normal_form(
            replace(join, right, minimum[right])), (left, right)


def check_face():
    parents = (0, 0, 2, 2, 3, 3, 4, 4, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8)
    internal = set(parents)
    face = set()
    for included in product(range(2), repeat=len(internal)):
        k = sum(included)
        if any(included[c] and not included[p] for c, p in enumerate(parents, 1) if c in internal):
            continue
        leaves = sum(included[p] for c, p in enumerate(parents, 1) if c not in internal)
        for j in range(max(0, k - 1), max(0, k - 1) + leaves + 1):
            face.add((18 - 2 * k, 0, 2 * k - j, j))
    target = (42, 0, 3, 9)
    actual = {triple for triple in combinations_with_replacement(sorted(face), 3)
              if tuple(map(sum, zip(*triple))) == target}
    assert actual == {
        ((6, 0, 3, 9), (18, 0, 0, 0), (18, 0, 0, 0)),
        ((14, 0, 1, 3),) * 3,
    }


if __name__ == "__main__":
    data = Path(__file__).with_name("certificates.txt").read_text().splitlines()
    for parents, _, weights in zip(data[::3], data[1::3], data[2::3]):
        check_buchberger(tuple(map(int, parents.split())), tuple(map(int, weights.split())))
    check_face()
    print("The Buchberger critical pairs and independently constructed cubic face agree")
