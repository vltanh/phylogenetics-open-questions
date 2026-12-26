"""Independent product-graph traversal and exact AMAP lift checks."""

from collections import deque
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from alignments import alignment_score, display_states, lift, make_block_problem
from alignments import posterior_gains, project
from barriers import Factor, climb, floor_path, highest_floor


def factor(scores, edges):
    adjacency = [[] for _ in scores]
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    return Factor(tuple(map(Q, scores)), tuple(tuple(row) for row in adjacency))


def total(factors, state):
    return sum(factors[i].scores[state[i]] for i in range(len(state)))


def reference_component(factors, start, floor):
    if total(factors, start) < floor:
        return set()
    reached = {start}
    queue = deque(reached)
    while queue:
        state = queue.popleft()
        for i, graph in enumerate(factors):
            for v in graph.neighbors[state[i]]:
                candidate = state[:i] + (v,) + state[i + 1:]
                if candidate not in reached and total(factors, candidate) >= floor:
                    reached.add(candidate)
                    queue.append(candidate)
    return reached


def check_path(factors, path, start, target, floor):
    assert path[0] == start and path[-1] == target
    assert all(total(factors, state) >= floor for state in path)
    for x, y in zip(path, path[1:]):
        changed = [i for i in range(len(x)) if x[i] != y[i]]
        assert len(changed) == 1
        i = changed[0]
        assert y[i] in factors[i].neighbors[x[i]]


def random_products():
    rng = Random(505)
    comparisons = 0
    for _ in range(160):
        factors = []
        for i in range(rng.randint(1, 4)):
            n = rng.randint(1, 5)
            scores = [Q(rng.randint(-6, 6), rng.choice((1, 2, 3))) for _ in range(n)]
            edges = [edge for edge in combinations(range(n), 2) if rng.random() < 0.55]
            factors.append(factor(scores, edges))
        states = tuple(product(*(range(len(f.scores)) for f in factors)))
        levels = sorted({total(factors, s) for s in states})
        for _ in range(8):
            start, target = rng.choices(states, k=2)
            floor = rng.choice(levels)
            reached = reference_component(factors, start, floor)
            path = floor_path(factors, start, target, floor)
            assert (path is not None) == (target in reached)
            if reached:
                closure = climb(factors, start, floor)
                assert closure.maximum == tuple(max(f.scores[s[i]] for s in reached)
                                                for i, f in enumerate(factors))
                check_path(factors, closure.path, start, closure.path[-1], floor)
            if path is not None:
                check_path(factors, path, start, target, floor)

            expected = next((level for level in reversed(levels)
                             if target in reference_component(factors, start, level)), None)
            actual = highest_floor(factors, start, target)
            assert (actual is None) == (expected is None)
            if actual is not None:
                assert actual[0] == expected
                check_path(factors, actual[1], start, target, expected)
            comparisons += 1
    print(f"{comparisons} random product queries checked by exhaustive product traversal.")


def interleaving_example():
    left = factor((5, 4, 7, 2, 10), tuple((i, i + 1) for i in range(4)))
    factors = (left, left)
    floor, path = highest_floor(factors, (0, 0), (4, 4))
    assert floor == 9
    check_path(factors, path, (0, 0), (4, 4), 9)
    assert floor_path(factors, (0, 0), (4, 4), 10) is None
    # A one-pass serial order has to take a score-2 state before the other rises above 5.
    assert 2 + 5 == 7 < floor
    print("Interleaving raises the maximum attainable bottleneck from serial floor 7 to 9.")


def pair_alignments():
    # Pair posteriors mix two crossed displays, with masses 3/5 and 2/5.
    table = ((0, Q(2, 5), 0), (0, 0, Q(2, 5)), (Q(3, 5), 0, 0))
    gains = posterior_gains(table, 0, 1, Q(1, 8)) | posterior_gains(table, 1, 2, Q(1, 8))
    rows = (frozenset((0, 1)), frozenset((1, 2)))
    factors, displays = make_block_problem((3, 3, 3), rows, gains)
    assert all(len(block) == 63 for block in displays)
    for graph in factors:
        assert all(u in graph.neighbors[v]
                   for u, adj in enumerate(graph.neighbors) for v in adj)
    states = tuple(product(range(63), repeat=2))
    for state in states:
        display = lift(displays, state)
        assert all(project(display, r) == displays[i][state[i]] for i, r in enumerate(rows))
        assert alignment_score(display, gains) == total(factors, state)

    start = tuple(next(i for i, w in enumerate(graph.scores) if w == Q(11, 10)) for graph in factors)
    target = tuple(max(range(63), key=graph.scores.__getitem__) for graph in factors)
    floor, path = highest_floor(factors, start, target)
    assert floor == Q(11, 10)
    assert total(factors, start) == Q(11, 5)
    assert total(factors, target) == Q(13, 5)
    check_path(factors, path, start, target, floor)
    assert target not in reference_component(factors, start, Q(6, 5))
    assert len(path) > 4
    print(f"{len(states)} lifted AMAP pair configurations checked. Exact native-score barrier {Q(11,5)-floor}.")


def triangle_blocks():
    lengths = (1, 1, 2, 1, 1)
    rows = (frozenset((0, 1, 2)), frozenset((2, 3, 4)))
    gains = {}
    for group in rows:
        for a, b in combinations(sorted(group), 2):
            for i in range(lengths[a]):
                for j in range(lengths[b]):
                    gains[((a, i), (b, j))] = Q(1 if (a+i+b+j) % 2 else -1, 3)
    factors, displays = make_block_problem(lengths, rows, gains)
    product_value = sum(max(g.scores) for g in factors)
    optimum = max(alignment_score(a, gains) for a in display_states(lengths, range(5)))
    assert optimum == product_value
    start = (0, 0)
    target = tuple(max(range(len(g.scores)), key=g.scores.__getitem__) for g in factors)
    floor, path = highest_floor(factors, start, target)
    check_path(factors, path, start, target, floor)
    for state in path:
        display = lift(displays, state)
        assert all(project(display, r) == displays[i][state[i]] for i, r in enumerate(rows))
        assert alignment_score(display, gains) == total(factors, state)
    print("Two cyclic comparison blocks glued through one shared row and matched exhaustive MSA optimization.")


if __name__ == "__main__":
    random_products()
    interleaving_example()
    pair_alignments()
    triangle_blocks()
