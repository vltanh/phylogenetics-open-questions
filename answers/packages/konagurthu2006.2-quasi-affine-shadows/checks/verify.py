"""Independent synthetic tests for masks, resets and incremental pruning."""
from collections import defaultdict
from itertools import combinations, product
from math import inf
from random import Random

from solver import Instance, Transform, incremental, tables


def prices(k, rng):
    opening = [[rng.randrange(7) for _ in range(k)] for _ in range(k)]
    extension = [[rng.randrange(1, 4) for _ in range(k)] for _ in range(k)]
    substitutions = {(i, j, a, b): rng.randrange(-3, 11)
                     for i, j in combinations(range(k), 2) for a, b in product("AB", repeat=2)}
    return opening, extension, lambda i, j, a, b: substitutions[i, j, a, b]


def verify_transform(rng):
    entries = 0
    for k in range(1, 9):
        for _ in range(8):
            opening, _, _ = prices(k, rng)
            values = [rng.randrange(-40, 40) if rng.randrange(4) else inf for _ in range(1 << k)]
            result = Transform(opening).apply(values)
            masks = [tuple(bool(p & (1 << i)) for i in range(k)) for p in range(1 << k)]
            for q, selected in enumerate(masks):
                expected = min(
                    previous - sum(opening[i][j] for i in range(k) for j in range(k)
                                   if selected[i] and not selected[j] and old[i] and not old[j])
                    for previous, old in zip(values, masks)
                )
                assert result[q] == expected
                entries += 1
    print(f"Compared {entries} transform outputs with literal mask-pair minima")


def paths(lengths, reset=False):
    def visit(x, p):
        if x == lengths:
            yield ()
        if reset and p:
            for rest in visit(x, 0):
                yield (0,) + rest
        for q in range(1, 1 << len(x)):
            nxt = tuple(a + bool(q & (1 << i)) for i, a in enumerate(x))
            if all(a <= b for a, b in zip(nxt, lengths)):
                for rest in visit(nxt, q):
                    yield (q,) + rest

    return visit((0,) * len(lengths), 0)


def witness(instance, path):
    x = [0] * instance.k
    columns = []
    vertices = [(tuple(x), 0)]
    for q in path:
        column = []
        for i, row in enumerate(instance.rows):
            if q & (1 << i):
                column.append(row[x[i]])
                x[i] += 1
            else:
                column.append(None)
        columns.append(column)
        vertices.append((tuple(x), q))
    assert tuple(x) == instance.lengths
    result = 0
    for i, j in combinations(range(instance.k), 2):
        previous = (False, False)
        for column in columns:
            a, b = column[i], column[j]
            status = (a is not None, b is not None)
            if status == (True, True):
                result += instance.substitution(i, j, a, b)
            elif status == (True, False):
                result += instance.extension[i][j]
                if previous != status:
                    result += instance.opening[i][j]
            elif status == (False, True):
                result += instance.extension[j][i]
                if previous != status:
                    result += instance.opening[j][i]
            previous = status
    return result, vertices


def verify_join():
    i = Instance(("ABA", "BBA"), [[0, 5], [5, 0]], [[0, 1], [1, 0]],
                 lambda i, j, a, b: 0 if a == b else 20)
    f, b = tables(i)
    x = (1, 3)
    assert f[x] == [7, 14, 14, 7]
    assert b[x] == [7, 2, 7, 7]
    assert min(f[x]) + min(b[x]) == 9
    assert min(f[x][p] + b[x][p] for p in range(4)) == 14
    assert [p for p in range(4) if f[x][p] + b[x][p] <= 14] == [0, 3]
    pair = Instance(("AA", "B"), i.opening, i.extension, i.substitution)
    assert witness(pair, [1, 0, 1, 2])[0] == 18
    assert witness(pair, [1, 1, 2])[0] == 13
    print("Verified the incompatible-mask join and score-changing reset witnesses")


def verify_shadow_tables(rng):
    visited = 0
    for k in (2, 3):
        for _ in range(30):
            rows = tuple("".join(rng.choices("AB", k=rng.randrange(3))) for _ in range(k))
            i = Instance(rows, *prices(k, rng))
            coords = tuple(product(*(range(length + 1) for length in i.lengths)))
            allowed = {(x, p) for x in coords for p in range(1 << k) if rng.randrange(4)}
            allowed.add(((0,) * k, 0))
            for use_reset in (False, True):
                f, b = tables(i, lambda x, p: (x, p) in allowed, allow_reset=use_reset)
                actual = defaultdict(lambda: inf)
                for path in paths(i.lengths, reset=use_reset):
                    cost, vertices = witness(i, path)
                    if all(state in allowed for state in vertices):
                        for state in vertices:
                            actual[state] = min(actual[state], cost)
                for x in coords:
                    for p in range(1 << k):
                        assert f[x][p] + b[x][p] == actual[x, p]
                        visited += 1
    print(f"Matched {visited} conditioned through-state distances by exhaustive paths")


def verify_incremental(rng):
    inputs = []
    for k, count in [(2, 12), (3, 30), (4, 36), (5, 18)]:
        for trial in range(count):
            length_cap = 2 if k == 5 else 3
            rows = tuple("".join(rng.choices("AB", k=rng.randrange(length_cap))) for _ in range(k))
            inputs.append(Instance(rows, *prices(k, rng)))
    checked_states = 0
    for i in inputs:
        incumbent = [1 << j for j, row in enumerate(i.rows) for _ in row]
        cost, path, _, shadows = incremental(i, incumbent)
        assert witness(i, path)[0] == cost
        for length in range(2, i.k + 1):
            for keep in combinations(range(i.k), length):
                part = i.project(keep)
                scored = [(witness(part, path)[0], path) for path in paths(part.lengths)]
                exact = min(value for value, _ in scored)
                if length == i.k:
                    assert cost == exact
                for value, path in scored:
                    if value != exact:
                        continue
                    for child in combinations(range(length), length - 1):
                        if len(child) < 2:
                            continue
                        labelled = tuple(keep[j] for j in child)
                        projected = [sum(1 << t for t, old in enumerate(child) if q & (1 << old))
                                     for q in path]
                        _, vertices = witness(i.project(labelled), projected)
                        assert all(state in shadows[labelled] for state in vertices)
                        checked_states += len(vertices)
    print(f"{len(inputs)} exact full optima and {checked_states} projected optimal states checked")


if __name__ == "__main__":
    rng = Random(83914)
    verify_transform(rng)
    verify_join()
    verify_shadow_tables(rng)
    verify_incremental(rng)
