"""Enumerate candidate centers from a designated pair of unit edit alignments."""

import argparse
from itertools import combinations
import json


def outgoing(x, y, i, j):
    if i < len(x) and j < len(y):
        yield i + 1, j + 1, x[i], y[j]
    if i < len(x):
        yield i + 1, j, x[i], ""
    if j < len(y):
        yield i, j + 1, "", y[j]


def suffix_costs(x, y, cap):
    """Shortest suffix costs in the cap-wide band, clipped above cap."""
    if abs(len(x) - len(y)) > cap:
        return {}
    costs = {(len(x), len(y)): 0}
    for i in range(len(x), -1, -1):
        for j in range(min(len(y), i + cap), max(0, i - cap) - 1, -1):
            if (i, j) == (len(x), len(y)):
                continue
            costs[i, j] = min(
                cap + 1,
                *(costs.get((ni, nj), cap + 1) + (a != b)
                  for ni, nj, a, b in outgoing(x, y, i, j)),
            )
    return costs


def distance_within(x, y, radius):
    return suffix_costs(x, y, radius).get((0, 0), radius + 1) <= radius


def bounded_alignments(x, y, cap, costs):
    """Yield every alignment of cost at most cap, pruning infeasible prefixes."""
    if costs.get((0, 0), cap + 1) > cap:
        return
    if not x and not y:
        yield []
        return

    def allowed(i, j, remaining):
        for ni, nj, a, b in outgoing(x, y, i, j):
            next_budget = remaining - (a != b)
            if costs.get((ni, nj), cap + 1) <= next_budget:
                yield ni, nj, (a, b), next_budget

    prefix = []
    stack = [iter(allowed(0, 0, cap))]
    while stack:
        step = next(stack[-1], None)
        if step is None:
            stack.pop()
            if prefix:
                prefix.pop()
            continue
        i, j, column, remaining = step
        if (i, j) == (len(x), len(y)):
            yield prefix + [column]
        else:
            prefix.append(column)
            stack.append(iter(allowed(i, j, remaining)))


def blends(columns, exact_second_cost=None):
    edits = [i for i, (a, b) in enumerate(columns) if a != b]
    cardinalities = range(len(edits) + 1) if exact_second_cost is None else [exact_second_cost]
    for n in cardinalities:
        for chosen in combinations(edits, n):
            take_second = set(chosen)
            yield "".join(b if i in take_second else a for i, (a, b) in enumerate(columns))


def neighbors(word, alphabet):
    for i, original in enumerate(word):
        prefix, suffix = word[:i], word[i + 1:]
        yield prefix + suffix
        for letter in alphabet:
            if letter != original:
                yield prefix + letter + suffix
    for i in range(len(word) + 1):
        for letter in alphabet:
            yield word[:i] + letter + word[i:]


def ball(word, radius, alphabet):
    frontier = {word}
    seen = set(frontier)
    yield word
    for _ in range(radius):
        frontier = {new for old in frontier for new in neighbors(old, alphabet)} - seen
        if not frontier:
            break
        yield from sorted(frontier)
        seen.update(frontier)


def candidates(x, y, radius, alphabet):
    """Yield every tight candidate, or a superset if the triangle bound has slack."""
    cap = 2 * radius
    costs = suffix_costs(x, y, cap)
    distance = costs.get((0, 0), cap + 1)
    if distance > cap:
        return
    slack = cap - distance
    for columns in bounded_alignments(x, y, cap, costs):
        alignment_slack = cap - sum(a != b for a, b in columns)
        for base in blends(columns, radius if slack == 0 else None):
            yield from ball(base, alignment_slack, alphabet)


def find_center(words, radius, alphabet, pair=(0, 1)):
    if radius < 0:
        raise ValueError("radius must be nonnegative")
    if any(set(word) - set(alphabet) for word in words):
        raise ValueError("an input uses a symbol outside the alphabet")
    if not words:
        return ""
    if len(words) == 1:
        return words[0]
    x, y = (words[i] for i in pair)
    for candidate in candidates(x, y, radius, alphabet):
        if all(distance_within(word, candidate, radius) for word in words):
            return candidate
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("radius", type=int)
    parser.add_argument("words", nargs="+")
    parser.add_argument("--alphabet", required=True, help="the full alphabet, as one word")
    parser.add_argument("--pair", type=int, nargs=2, default=(0, 1),
                        help="two zero-based input positions")
    args = parser.parse_args()
    print(json.dumps({"center": find_center(args.words, args.radius, tuple(set(args.alphabet)), args.pair)}))


if __name__ == "__main__":
    main()
