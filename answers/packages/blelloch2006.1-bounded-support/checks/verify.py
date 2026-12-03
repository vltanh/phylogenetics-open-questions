"""Compare the split search with independent topology and vertex-label enumeration."""

from functools import cache
from itertools import combinations, product
from random import Random

from solve import solve


@cache
def topologies(n):
    if n == 2:
        return (((0, 1),),)
    result = []
    for tree in topologies(n - 1):
        renamed = tuple((a if a < n - 1 else a + 1, b if b < n - 1 else b + 1)
                        for a, b in tree)
        for index, (a, b) in enumerate(renamed):
            junction = 2 * n - 3
            result.append(renamed[:index] + renamed[index + 1:]
                          + ((a, junction), (b, junction), (n - 1, junction)))
    return tuple(result)


def admissible_cost(values, edges, allowed):
    states = set(values)
    changes = 0
    components = {s: values.count(s) for s in states}
    for a, b in edges:
        if values[a] == values[b]:
            components[values[a]] -= 1
        else:
            changes += 1
    if all(count == 1 for s, count in components.items() if s not in allowed):
        return changes
    return None


@cache
def best_column(observed, tree, allowed):
    n = len(observed)
    scores = (admissible_cost(observed + internal, tree, allowed)
              for internal in product(set(observed), repeat=n - 2))
    return min((value for value in scores if value is not None), default=10**6)


def oracle(rows, eligible):
    n = len(rows)
    columns = tuple(zip(*rows))
    permits = [frozenset(state for state in set(col) if (j, state) in eligible)
               for j, col in enumerate(columns)]
    return min(sum(best_column(col, tree, active) - len(set(col)) + 1
                   for col, active in zip(columns, permits))
               for tree in topologies(n))


def validate(tree, rows, eligible):
    edges, labels, taxa = (tree[key] for key in ("edges", "labels", "taxa"))
    assert len(set(map(tuple, labels))) == len(labels)
    adjacency = [set() for _ in labels]
    assert len(edges) == len(labels) - 1
    for a, b in edges:
        assert a != b and b not in adjacency[a]
        adjacency[a].add(b)
        adjacency[b].add(a)
    visited, remaining = set(), [0]
    while remaining:
        vertex = remaining.pop()
        if vertex not in visited:
            visited.add(vertex)
            remaining.extend(adjacency[vertex] - visited)
    assert len(visited) == len(labels)
    assert [tuple(labels[j]) for j in taxa] == list(rows)
    total = 0
    for j, values in enumerate(zip(*labels)):
        active = {state for column, state in eligible if column == j}
        score = admissible_cost(values, edges, active)
        assert score is not None
        total += score
    assert total == tree["mutations"]
    return total - tree["baseline"]


def compare(rows, b, caps=(0, 1, 2), eligible=None):
    if eligible is None:
        eligible = {(j, state) for j, col in enumerate(zip(*rows)) for state in set(col)
                    if col.count(state) <= b}
    expected = oracle(rows, eligible)
    for q in caps:
        result = solve(rows, q, b, eligible)
        assert (result is not None) == (expected <= q), (rows, q, b, expected)
        if result is not None:
            assert expected <= validate(result, rows, eligible) <= q
    return expected


def all_columns(n):
    for col in product(range(3), repeat=n):
        if all(value <= len(set(col[:i])) for i, value in enumerate(col)):
            yield col


def main():
    exhaustive = 0
    for columns in product(tuple(all_columns(4)), repeat=3):
        rows = tuple(zip(*columns))
        compare(rows, 2)
        exhaustive += 1
    rng = Random(2006)
    for i in range(120):
        rows = tuple(tuple(rng.randrange(3 if i % 2 == 0 else 4) for _ in range(4))
                     for _ in range(5))
        b = rng.choice((1, 2, 3))
        eligible = {(j, s) for j, col in enumerate(zip(*rows)) for s in set(col)
                    if col.count(s) <= b and rng.randrange(2)}
        compare(rows, b, eligible=eligible)
    # A ternary obstruction first seen at three columns.
    triple_only = ((1, 0, 2), (1, 2, 1), (2, 1, 0),
                   (0, 1, 0), (0, 1, 1), (0, 0, 0))
    for pair in combinations(zip(*triple_only), 2):
        assert solve(tuple(zip(*pair)), 0, 0) is not None
    assert compare(triple_only, 2, eligible={(0, 1)}) == 1

    # Enlarge the matrix with distinct rows by adding private columns.
    # The original obstruction survives and the eligible support stays two.
    added = 36
    padded = [row + (0,) * added for row in triple_only]
    padded.extend((0, 0, 0) + tuple(int(i == j) for j in range(added))
                  for i in range(added))
    assert len(set(padded)) == len(padded)
    assert solve(padded, 0, 2, {(0, 1)}) is None
    answer = solve(padded, 1, 2, {(0, 1)})
    assert answer is not None
    assert validate(answer, padded, {(0, 1)}) == 1
    print(f"{exhaustive:,} exhaustive four-taxon matrices, 120 sampled five-taxon matrices, "
          "one ternary obstruction, and one padded bounded-support instance passed")



if __name__ == "__main__":
    main()
