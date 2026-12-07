"""Check synthetic labelled alignment graphs with literal arcs and relaxation."""

from fractions import Fraction
from itertools import combinations, product
from math import inf
from random import Random

from solver import Instance, incremental, tables


def moves(instance, vertex, resets):
    coordinate, incoming = vertex
    active = tuple(i for i, used in enumerate(coordinate) if used < instance.lengths[i])
    if resets and incoming:
        yield (coordinate, 0), 0
    for width in range(1, len(active) + 1):
        for subset in combinations(active, width):
            chosen = set(subset)
            successor = tuple(used + (i in chosen) for i, used in enumerate(coordinate))
            cost = 0
            for i, j in combinations(range(instance.k), 2):
                if i in chosen and j in chosen:
                    cost += instance.substitution(i, j, instance.rows[i][coordinate[i]],
                                                  instance.rows[j][coordinate[j]])
                elif (i in chosen) != (j in chosen):
                    emitting, gap = (i, j) if i in chosen else (j, i)
                    cost += instance.extension[emitting][gap]
                    if not (incoming >> emitting & 1) or incoming >> gap & 1:
                        cost += instance.opening[emitting][gap]
            yield (successor, sum(2 ** i for i in chosen)), cost


def literal_distances(vertices, arcs, sources):
    distance = {vertex: 0 if vertex in sources else inf for vertex in vertices}
    for _ in range(len(vertices)):
        changed = False
        for source, target, cost in arcs:
            candidate = distance[source] + cost
            if candidate < distance[target]:
                distance[target] = candidate
                changed = True
        if not changed:
            return distance
    raise AssertionError("A finite alignment graph should be acyclic")


def check_distances():
    rng = Random(192006)
    for trial in range(24):
        lengths = (2, 1, 1) if trial % 2 else (1, 0, 2)
        rows = tuple(tuple(rng.randrange(3) for _ in range(length)) for length in lengths)
        opening = [[Fraction(rng.randrange(7), 5) for _ in rows] for _ in rows]
        extension = [[Fraction(rng.randrange(-7, 7), 11) for _ in rows] for _ in rows]
        values = {(i, j, a, b): Fraction(rng.randrange(-9, 9), 13)
                  for i, j in combinations(range(len(rows)), 2)
                  for a, b in product(range(3), repeat=2)}
        instance = Instance(rows, opening, extension, lambda i, j, a, b: values[i, j, a, b])
        vertices = list(product(product(*(range(n + 1) for n in lengths)), range(2 ** len(rows))))
        allowed = frozenset(vertex for vertex in vertices if rng.randrange(5))
        start = ((0, 0, 0), 0)
        for resets in (False, True):
            arcs = [(source, target, cost)
                    for source in vertices if source in allowed
                    for target, cost in moves(instance, source, resets) if target in allowed]
            expected_forward = literal_distances(vertices, arcs, allowed & {start})
            expected_backward = literal_distances(
                vertices, [(target, source, cost) for source, target, cost in arcs],
                {vertex for vertex in allowed if vertex[0] == lengths},
            )
            actual_forward, actual_backward = tables(instance, lambda x, p: (x, p) in allowed, resets)
            for coordinate, incoming in vertices:
                assert actual_forward[coordinate][incoming] == expected_forward[coordinate, incoming]
                assert actual_backward[coordinate][incoming] == expected_backward[coordinate, incoming]


def check_ties():
    k = 5
    rows = ((0,),) * k
    zero = [[0] * k for _ in rows]
    instance = Instance(rows, zero, zero, lambda *_: 0)
    optimum, path, _, shadows = incremental(instance, [1 << i for i in range(k)])
    assert optimum == instance.score(path) == 0
    for mask in product(range(k), repeat=k):
        if set(mask) != set(range(max(mask) + 1)):
            continue
        for width in range(2, k):
            for subset in combinations(range(k), width):
                used = [0] * width
                assert (tuple(used), 0) in shadows[subset]
                for column in range(max(mask) + 1):
                    outgoing = 0
                    for index, row in enumerate(subset):
                        if mask[row] == column:
                            used[index] += 1
                            outgoing |= 1 << index
                    assert (tuple(used), outgoing) in shadows[subset]


if __name__ == "__main__":
    check_distances()
    check_ties()
    print("PASS: exact rational graph distances and every tied projection on singleton toy rows")
