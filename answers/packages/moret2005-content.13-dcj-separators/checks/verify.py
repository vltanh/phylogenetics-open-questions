#!/usr/bin/env python3
"""Check DCJ projection, Steiner scoring, and exact shared-state composition."""
from collections import deque
from functools import cache
from itertools import combinations, product
from random import Random


@cache
def matchings(ends):
    if not ends:
        return ((),)
    first, *others = ends
    result = [((first,),) + rest for rest in matchings(tuple(others))]
    for mate in others:
        residual = tuple(end for end in others if end != mate)
        result.extend(((first, mate),) + rest for rest in matchings(residual))
    return tuple(result)


@cache
def moves(state):
    neighbors = set()
    for size in (1, 2):
        for chosen in combinations(state, size):
            affected = tuple(sorted(end for block in chosen for end in block))
            keep = set(state) - set(chosen)
            for replacement in matchings(affected):
                if len(replacement) <= 2:
                    neighbors.add(tuple(sorted(keep | set(replacement))))
    neighbors.discard(state)
    return frozenset(neighbors)


def project(state, fixed):
    affected_blocks = [block for block in state if set(block) & set(fixed)]
    mates = tuple(sorted(set(end for block in affected_blocks for end in block) - set(fixed)))
    retained = set(state) - set(affected_blocks)
    return tuple(sorted(retained | ({mates} if mates else set())))


def verify_projection():
    checks = 0
    for n in range(8):
        ends = tuple(range(n))
        blocks = list(combinations(ends, 1)) + list(combinations(ends, 2))
        for state in matchings(ends):
            for block in blocks:
                image = project(state, block)
                assert image in matchings(tuple(end for end in ends if end not in block))
                for other in moves(state):
                    projected = project(other, block)
                    assert projected == image or projected in moves(image)
                    checks += 1
                if block in state:
                    assert tuple(sorted(image + (block,))) == state
    return checks


def bfs(start):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        for other in moves(state):
            if other not in distance:
                distance[other] = distance[state] + 1
                queue.append(other)
    return distance


@cache
def distances(ends):
    return tuple((state, bfs(state)) for state in matchings(ends))


def steiner(ends, terminals):
    terminals = tuple(sorted(set(terminals)))
    if len(terminals) < 2:
        return 0
    rows = dict(distances(ends))
    values = {1 << i: rows[terminal] for i, terminal in enumerate(terminals)}
    complete = (1 << len(terminals)) - 1
    for mask in range(1, complete + 1):
        if mask in values:
            continue
        partitions = [subset for subset in range(1, mask)
                      if subset & mask == subset and subset < (mask ^ subset)]
        joined = {x: min(values[subset][x] + values[mask ^ subset][x]
                         for subset in partitions) for x in rows}
        values[mask] = {v: min(rows[v][u] + cost for u, cost in joined.items()) for v in rows}
    return values[complete][terminals[0]]


def explicit_quartet(ends, quartet):
    distances_by_state = dict(distances(ends))
    a, b, c, d = quartet
    orders = ((a, b, c, d), (a, c, b, d), (a, d, b, c))
    return min(distances_by_state[x][a] + distances_by_state[x][b] + distances_by_state[x][y]
               + distances_by_state[y][c] + distances_by_state[y][d]
               for a, b, c, d in orders for x, y in product(distances_by_state, repeat=2))


def shrink(ends, terminals):
    shared = set.intersection(*(set(state) for state in terminals))
    for block in sorted(shared):
        terminals = [project(state, block) for state in terminals]
        ends = tuple(end for end in ends if end not in block)
    return ends, terminals


def verify_steiner():
    rng = Random(13)
    for n in (4, 5, 6):
        ends = tuple(range(n))
        genomes = matchings(ends)
        for _ in range(30):
            observed = rng.choices(genomes, k=4)
            residual, projected = shrink(ends, observed)
            optimum = explicit_quartet(ends, observed)
            assert optimum == steiner(ends, observed) == steiner(residual, projected)
            assert len(residual) <= 4 * optimum and len(set(projected)) <= optimum + 1
    a = ((0, 1), (2, 3))
    b = ((0, 2), (1, 3))
    row_a, row_b = bfs(a), bfs(b)
    assert min(row_a.values()) == min(row_b.values()) == 0
    assert min(row_a[h] + row_b[h] for h in row_a) == 1
    # Two switches meet the budget bounds in the same instance.
    a = ((0, 1), (2, 3), (4, 5), (6, 7))
    b = ((0, 2), (1, 3), (4, 5), (6, 7))
    c = ((0, 2), (1, 3), (4, 6), (5, 7))
    assert b in moves(a) and c in moves(b) and bfs(a)[c] == 2
    residual, terminals = shrink(tuple(range(8)), [a, b, c])
    assert len(residual) == 8 and len(set(terminals)) == 3


if __name__ == "__main__":
    count = verify_projection()
    verify_steiner()
    print(f"Verified {count} projected moves and 90 exact quartet scores, "
          "including the boundary-conflict and sharpness examples.")
