"""Enumerate distinct terminal strict split sets on small profiles.

Each input supplies its taxon list and one side of each interior split.
The other side is the complement within the input. Pendants are implicit.
"""

import argparse
import json
from itertools import combinations
from pathlib import Path


def split(left, right):
    a, b = frozenset(left), frozenset(right)
    if not a or not b or a & b:
        raise ValueError("Split parts must be disjoint and nonempty.")
    return (a, b) if min(a) < min(b) else (b, a)


def key(pair):
    return tuple(tuple(sorted(part)) for part in pair)


def crosses(p, q):
    return all(a & b for a in p for b in q)


def parse(profile):
    if not profile:
        raise ValueError("Supply a nonempty list of input trees.")
    trees = []
    for row in profile:
        xs = row["taxa"]
        if not isinstance(xs, list) or not all(isinstance(x, str) and x for x in xs):
            raise ValueError("Use nonempty string identifiers.")
        taxa = frozenset(xs)
        if len(taxa) < 2 or len(taxa) != len(xs):
            raise ValueError("Each domain must list distinct taxa and have size at least two.")
        edges = {split({x}, taxa - {x}) for x in taxa}
        for side in row["sides"]:
            if not isinstance(side, list) or len(set(side)) != len(side) or not set(side) <= taxa:
                raise ValueError("Supply a subset of the listed taxa.")
            left = frozenset(side)
            edges.add(split(left, taxa - left))
        if any(crosses(p, q) for p, q in combinations(edges, 2)):
            raise ValueError("Input tree has incompatible splits.")
        trees.append((taxa, edges))
    return trees


def internal(p):
    return all(len(part) >= 2 for part in p)


def successors(state, core=False):
    for i, j in combinations(range(len(state)), 2):
        p, q = state[i], state[j]
        if core and not (internal(p) and internal(q)):
            continue
        for a, b in (p, p[::-1]):
            for c, d in (q, q[::-1]):
                if a & c and b & c and b & d and not a & d:
                    left, right = split(a, b | d), split(a | c, d)
                    if (left, right) != (p, q):
                        new = list(state)
                        new[i], new[j] = left, right
                        yield tuple(new), (i, j)


def descend(start):
    """Return a terminal array and a productive sequence of index pairs."""
    state = start
    order = []
    while step := next(successors(state), None):
        state, pair = step
        order.append(pair)
    return state, order


def strict(trees, state):
    domain = frozenset().union(*(xs for xs, _ in trees))
    candidates = {p for p in state if p[0] | p[1] == domain}
    candidates.update(split({x}, domain - {x}) for x in domain)

    def accepted(p):
        for xs, edges in trees:
            a, b = p[0] & xs, p[1] & xs
            if a and b and split(a, b) not in edges:
                return False
        return True

    return frozenset(p for p in candidates if accepted(p))


def outcomes(trees):
    start = tuple(sorted(set().union(*(edges for _, edges in trees)), key=key))
    pending = [(start, [])]
    visited = set()
    answers = {}
    while pending:
        state, path = pending.pop()
        if state in visited:
            continue
        visited.add(state)
        steps = list(successors(state, core=True))
        if steps:
            pending.extend((after, path + [pair]) for after, pair in steps)
        else:
            final, suffix = descend(state)
            answers.setdefault(strict(trees, final), path + suffix)
    return start, answers


def solve(profile):
    initial, answers = outcomes(parse(profile))
    result = []
    for displayed, moves in answers.items():
        crossings = [
            (key(p), key(q)) for p, q in combinations(sorted(displayed, key=key), 2) if crosses(p, q)
        ]
        result.append({"moves": moves, "strict": sorted(map(key, displayed)), "crossings": crossings})
    return {"initial": list(map(key, initial)), "outcomes": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path)
    print(json.dumps(solve(json.loads(parser.parse_args().profile.read_text())), indent=2))
