"""Rebuild the source Cactus quotient for every refinement on small inputs."""

from itertools import combinations, product
from random import Random

from optimize import matching_instance, optimal_groups, retained_columns


def components(vertices, edges, excluded=()):
    neighbors = {v: set() for v in vertices}
    for index, (a, b) in enumerate(edges):
        if index not in excluded:
            neighbors[a].add(b)
            neighbors[b].add(a)
    representatives = {}
    for start in vertices:
        if start in representatives:
            continue
        stack = [start]
        representatives[start] = start
        while stack:
            for v in neighbors[stack.pop()]:
                if v not in representatives:
                    representatives[v] = start
                    stack.append(v)
    return representatives


def chain_lengths(nrows, blocks):
    # Endpoints of the indexed block edges, followed by the shared stub ends and root.
    start, end, origin = range(2 * len(blocks), 2 * len(blocks) + 3)
    vertices = range(origin + 1)
    adjacency = []
    for row in range(nrows):
        retained = [index for index, (_, group) in enumerate(blocks) if row in group]
        walk = [start]
        for index in sorted(retained, key=lambda i: blocks[i][0]):
            walk.extend((2 * index, 2 * index + 1))
        walk.append(end)
        adjacency.extend(zip(walk[::2], walk[1::2]))
    group_of = components(vertices, adjacency)
    block_edges = [(2 * i, 2 * i + 1) for i in range(len(blocks))]
    g1 = [(group_of[a], group_of[b]) for a, b in (*block_edges, (start, origin), (end, origin))]
    v1 = sorted(set(group_of.values()))

    deletion_partitions = [components(v1, g1, cut)
                           for size in range(3) for cut in combinations(range(len(g1)), size)]
    signatures = {v: tuple(part[v] for part in deletion_partitions) for v in v1}
    dense = {row: i for i, row in enumerate(sorted(set(signatures.values())))}
    g2 = [(dense[signatures[a]], dense[signatures[b]]) for a, b in g1]
    v2 = range(len(dense))

    bridges = []
    degree = [0 for _ in v2]
    for index, (a, b) in enumerate(g2):
        if a != b:
            deleted = components(v2, g2, (index,))
            if deleted[a] != deleted[b]:
                bridges.append((a, b))
                degree[a] += 1
                degree[b] += 1
    trees = components(v2, bridges)
    leaders = {}
    merge = {v: leaders.setdefault(trees[v], v) if degree[v] != 2 else v for v in v2}
    g3 = [(merge[a], merge[b]) for a, b in g2]

    def path(source, target, excluded):
        stack, parents = [source], {source: (-1, -1)}
        while target not in parents:
            assert stack, (g3, excluded)
            here = stack.pop()
            for idx, (a, b) in enumerate(g3):
                if idx != excluded and a != b and here in (a, b):
                    there = b if a == here else a
                    if there not in parents:
                        parents[there] = here, idx
                        stack.append(there)
        while target != source:
            target, idx = parents[target]
            yield idx

    cycles = {frozenset((*path(a, b, idx), idx)) for idx, (a, b) in enumerate(g3)}
    assert sum(map(len, cycles)) == len(g3)
    return sorted(sum(index < len(blocks) for index in cycle) for cycle in cycles)


def partitions(rows):
    if not rows:
        yield ()
        return
    head, *tail = rows
    for part in partitions(tail):
        yield ((head,), *part)
        for idx, group in enumerate(part):
            yield (*part[:idx], (head, *group), *part[idx + 1:])


def all_refinements(rows):
    columns = sorted(frozenset().union(*rows))
    choices = []
    for column in columns:
        support = tuple(index for index, row in enumerate(rows) if column in row)
        choices.append([[(column, group) for group in part if len(group) > 1]
                        for part in partitions(support)])
    for parts in product(*choices):
        yield [block for part in parts for block in part]


def scan(rows, alpha):
    best, literal, count = 0, None, 0
    for candidate in all_refinements(rows):
        lengths = chain_lengths(len(rows), candidate)
        weight = sum(len(group) for _, group in candidate)
        if all(length >= alpha for length in lengths if length):
            best = max(best, weight)
        if all(length >= alpha for length in lengths):
            literal = max(weight, literal) if literal is not None else weight
        count += 1
    return best, literal, count


def assert_case(rows, alpha):
    expected, strict_expected, count = scan(rows, alpha)
    for include_empty, score in [(False, expected), (True, strict_expected)]:
        groups = optimal_groups(rows, alpha, include_empty)
        if groups is None:
            assert score is None
            continue
        blocks = retained_columns(rows, groups)
        assert sum(len(group) for _, group in blocks) == score, (rows, groups, score)
        assert all(length >= alpha for length in chain_lengths(len(rows), blocks)
                   if include_empty or length)
    vertices, pairs, triples, initial = matching_instance(rows, alpha)
    assert set.union(*(set(edge) for edge in initial)) == vertices
    for group, value in triples.items():
        assert sum(pairs[edge] for edge in combinations(group, 2)) <= 2 * value
    return count


def main():
    checked = 0
    refinements = 0
    options = [frozenset(group) for k in range(4) for group in combinations(range(3), k)]
    for n in (2, 3):
        for rows in product(options, repeat=n):
            for alpha in (1, 2, 3):
                if max(map(len, rows)) < 2 * alpha:
                    refinements += assert_case(rows, alpha)
                    checked += 1
    rng = Random(1729)
    for _ in range(100):
        n = rng.choice([3, 4, 5])
        rows = tuple(frozenset(rng.sample(range(5), rng.choice([1, 2, 3])))
                     for row in range(n))
        refinements += assert_case(rows, 2)
        checked += 1

    rows = (frozenset((0, 1, 2)), frozenset((0, 1, 3)), frozenset((0, 2, 3)))
    whole = [(0, (0, 1, 2)), (1, (0, 1)), (2, (0, 2)), (3, (1, 2))]
    assert chain_lengths(3, whole) == [1, 1, 1, 1]
    assert max(chain_lengths(3, retained_columns(rows, optimal_groups(rows, 2)))) == 2
    assert optimal_groups(rows, 2, True) is None
    for alpha in range(2, 19):
        rows = tuple(frozenset(range(alpha + 2)) - {alpha - 1 + row} for row in range(3))
        whole = [(column, tuple(row for row in range(3) if column in rows[row]))
                 for column in range(alpha + 2)]
        assert max(chain_lengths(3, whole)) < alpha
        selected = retained_columns(rows, optimal_groups(rows, alpha))
        assert sum(len(group) for _, group in selected) == 2 * alpha
        assert max(chain_lengths(3, selected)) == alpha
    print({"inputs": checked, "recomputed refinements": refinements, "short-chain thresholds": 17})


if __name__ == "__main__":
    main()
