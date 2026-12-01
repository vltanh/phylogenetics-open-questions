#!/usr/bin/env python3
"""Exact six-taxon checkpoint; not a uniform-in-taxon recovery theorem."""
from collections import Counter
import json
from pathlib import Path

BALANCED = ((0, 8), (1, 6), (2, 6), (3, 9), (4, 8), (5, 9),
            (6, 7), (7, 8), (7, 9))
CATERPILLAR = ((0, 9), (1, 6), (2, 6), (3, 7), (4, 8), (5, 9),
               (6, 7), (7, 8), (8, 9))


def partitions(n):
    def extend(word, top):
        if len(word) == n:
            yield tuple(word)
            return
        for state in range(top + 2):
            yield from extend(word + [state], max(top, state))
    yield from extend([0], 0)


def score(edges, character):
    adjacent = {}
    for u, v in edges:
        adjacent.setdefault(u, []).append(v)
        adjacent.setdefault(v, []).append(u)

    def visit(v, parent):
        if v < 6:
            return {character[v]}, 0
        children = [visit(w, v) for w in adjacent[v] if w != parent]
        states, cost = children[0]
        for other, child_cost in children[1:]:
            overlap = states & other
            cost += child_cost + (not overlap)
            states = overlap if overlap else states | other
        return states, cost
    return visit(6, -1)[1]


def main():
    coefficients = Counter()
    number = 0
    for character in partitions(6):
        number += 1
        states = max(character) + 1
        coefficients[states] += score(BALANCED, character) - score(CATERPILLAR, character)
    assert number == 203
    assert dict(coefficients) == {1: 0, 2: 0, 3: 2, 4: 0, 5: 0, 6: 0}
    result = {
        "status": "Partial checkpoint; not a claimed solution",
        "partitions_checked": number,
        "falling_factorial_coefficients": dict(coefficients),
        "mean_balanced_minus_caterpillar": "2*(r-1)*(r-2)/r**5",
        "scope": "Six taxa, every integer alphabet size r>=3",
        "lean_formalized": False,
        "remaining": "Uniform growing-taxon separation simultaneous with compatibility recovery",
    }
    target = Path(__file__).with_name("noise-checkpoint.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
