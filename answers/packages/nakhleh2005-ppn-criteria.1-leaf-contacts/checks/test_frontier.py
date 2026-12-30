"""Independent checks of loan scores, weighted search and the split obstruction."""

from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from frontier import check_tree, combine, displayed, solve, table


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return [labels[0]]
    out = []
    for k in range(len(labels) - 1):
        for tail in combinations(labels[1:], k):
            other = tuple(i for i in labels[1:] if i not in tail)
            for a in trees((labels[0],) + tail):
                for b in trees(other):
                    out.append((a, b))
    return out


def changes(t, c):
    if isinstance(t, int):
        return {c[t]}, 0
    x, a = changes(t[0], c)
    y, b = changes(t[1], c)
    return x & y or x | y, a + b + (not x & y)


def prices(example):
    values = set()
    for t in trees(tuple(range(1, 6))):
        excess = [changes((0, t), c)[1] - 1 for c in example["patterns"]]
        pairs = list(zip(example["weights"], excess))
        values.add((sum(w for w, x in pairs if x), sum(w * x for w, x in pairs)))
    assert len(trees(tuple(range(1, 6)))) == 105
    assert {v for v in values if not any(
        u != v and u[0] <= v[0] and u[1] <= v[1] for u in values)
    } == {(7, 12), (9, 11), (10, 10)}
    results = solve(example)
    assert [p["score"] for p in results] == [(7, 2, 12), (9, 2, 11), (10, 2, 10)]
    for z in results:
        t = example["trees"][z["tree"]]
        for row, q in zip(example["patterns"], z["histories"]):
            assert valid(t, row, q)
        assert z["score"][2] == sum(
            w * sum(a != b for a, b in zip(q, t["parent"]))
            for q, w in zip(z["histories"], example["weights"]))
    expanded = dict(example)
    expanded.pop("weights")
    expanded["patterns"] = [c for c, w in zip(example["patterns"], example["weights"])
                            for _ in range(w)]
    assert [p["score"] for p in solve(expanded)] == [p["score"] for p in results]


def all_colors(t, row):
    leaves = dict(zip(t["samples"], row))
    domains = [[leaves[x]] if x in leaves else sorted(set(row)) for x in range(len(t["parent"]))]
    return product(*domains)


def valid(t, row, q):
    for c in all_colors(t, row):
        if any(c[x] != c[y] and y != t["parent"][x] for x, y in enumerate(q)):
            continue
        if sum(c[x] != c[y] for x, y in enumerate(q)) == len(set(row)) - 1:
            return True
    return False


def grid_check():
    t = dict(parent=[4, 4, 5, 5, 6, 6, 6], date=[2, 2, 2, 2, 1, 1, 0],
             samples=[0, 1, 2, 3])
    pairs = check_tree(t, 4)
    patterns = list(product(range(3), repeat=4))
    rows = table(t, patterns, pairs)
    for row, options in zip(patterns, rows):
        m = min(sum(c[x] != c[y] for x, y in enumerate(t["parent"])) for c in all_colors(t, row))
        assert min(map(len, options)) == m - len(set(row)) + 1
        assert all(valid(t, row, q) for _, q in options.values())
    for allowed in [[], [(4, 5)], [(0, 2), (4, 5)], [(1, 3), (0, 1), (1, 2), (4, 5)]]:
        samples = patterns[::7]
        rows = table(t, samples, allowed)
        for row, choices in zip(samples, rows):
            answers = {support for support, q, _, _ in displayed(t, allowed) if valid(t, row, q)}
            assert set(choices) == {x for x in answers if not any(y < x for y in answers)}


def earlier_contact():
    # The contemporaneous vertices 6 and 7 subtend the pairs 01 and 23.
    t = dict(parent=[6, 6, 7, 7, 8, 9, 8, 9, 10, 10, 10],
             date=[3] * 6 + [2, 2, 1, 1, 0], samples=list(range(6)), allow=[[6, 7]])
    row = [1, 1, 1, 1, 0, 0]
    assert not solve(dict(trees=[dict(t, allow=[])], patterns=[row]))
    assert solve(dict(trees=[t], patterns=[row]))[0]["score"] == (1, 1, 1)
    # Intermediate support cardinality alone loses the shared edge.
    a, b = frozenset({0}), frozenset({1})
    assert set(combine([{a: (1, 0), b: (1, 1)}, {b: (1, 2)}], [1, 2])) == {b}


if __name__ == "__main__":
    prices(json.loads(Path(__file__).with_name("example.json").read_text()))
    grid_check()
    earlier_contact()
    print("PASS genetic scores, witnesses, multiplicities, pruning, grid and ancestral contact")
