#!/usr/bin/env python3
"""Check every bounded chart using graph distances, independently of Lean."""
from collections import deque
from itertools import product, permutations
import json
from pathlib import Path


def join(left, right):
    return right if left is None else left if right is None else (left, right)


def prepend(xs, tree=None):
    for x in reversed(xs):
        tree = join(x, tree)
    return tree


def state(tree, outgroup):
    graph = {}
    fresh = 10

    def edge(a, b):
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)

    def build(t):
        nonlocal fresh
        if isinstance(t, int):
            return t
        u = fresh
        fresh += 1
        edge(u, build(t[0]))
        edge(u, build(t[1]))
        return u

    edge(build(tree), 3 if outgroup else 4)

    def distance(a, b):
        queue = deque([(a, -1, 0)])
        while queue:
            u, parent, dist = queue.popleft()
            if u == b:
                return dist
            queue.extend((v, u, dist + 1) for v in graph[u] if v != parent)
        raise AssertionError("missing leaf")

    values = [distance(0, 1) + distance(2, 3),
              distance(0, 2) + distance(1, 3),
              distance(0, 3) + distance(1, 2)]
    minimum = min(values)
    assert values.count(minimum) == 1
    assert sorted(values)[1] == sorted(values)[2]
    return values.index(minimum)


def exceptional(a, c):
    if a == 4:
        return {2, 3}
    if a == 3:
        return {1, 2}
    if a == 2 and c == 1:
        return {0, 1}
    return set()


def main():
    diagrams = moves = distinct_pairs = distributions = 0
    for a, c, root in product(range(5), range(5), (False, True)):
        if a+c > (3 if root else 4):
            continue
        A, C = list(range(a)), list(range(a, a+c))
        D = list(range(a+c, 3 if root else 4))
        central = state(prepend(D, join(prepend(A), prepend(C))), root)
        states = {}
        for x in A:
            moved = prepend(D, join(prepend([y for y in A if y != x]),
                                    join(x, prepend(C))))
            states[x] = state(moved, root)
            assert (states[x] != central) == (x in exceptional(a, c))
            moves += 1
        for x, y in permutations(exceptional(a, c), 2):
            assert states[x] != states[y]
            distinct_pairs += 1
        diagrams += 1
    for p, b, c, d in product(range(5), repeat=4):
        if p+b+c+d != 4:
            continue
        expected = (p if p+b == 2 and c == d == 1 else
                    max(p-1, 0) if p+b == 3 and c+d == 1 else
                    max(p-2, 0) if p+b == 4 else 0)
        assert len(exceptional(p+b, c) & set(range(p))) == expected
        assert expected <= 2
        distributions += 1
    result={"graph_diagrams": diagrams, "single_leaf_moves": moves,
                      "ordered_alternative_pairs": distinct_pairs,
                      "block_distributions": distributions,
                      "method": "integer graph distances and four-point condition",
                      "lean_compiled": False, "result": "PASS"}
    text=json.dumps(result,indent=2)+"\n"
    Path(__file__).with_name("smallchart-results.json").write_text(text)
    print(text,end="")


if __name__ == "__main__":
    main()
