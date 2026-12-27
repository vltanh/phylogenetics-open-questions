"""Independent oracles for the streamed hardwired RF algorithm."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import random
from types import SimpleNamespace

from solve import Side, certificate, distance, keys, splits


def explicit(graph):
    rows = []
    for start in range(len(graph["labels"])):
        seen = set()
        stack = [start]
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(graph["children"][v])
        rows.append(frozenset(graph["labels"][v] for v in seen
                              if graph["labels"][v] is not None))
    return rows


def check_pair(a, b, width):
    left, right = explicit(a), explicit(b)
    x, y = keys(a, b, width)
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            assert (p == q) == (x[i] is not None and x[i] == y[j]), (a, b, i, j)
    c, d = Counter(left), Counter(right)
    expected = Fraction(sum((c-d).values()) + sum((d-c).values()), 2)
    assert distance(a, b, width) == expected
    if width != 1:
        assert distance(b, a, 1) == expected
    u, v = Side(a), Side(b)
    u.complete(v.sink)
    v.complete(u.sink)
    chosen = certificate(u, v)
    for side, other, rows in [(u, v, left), (v, u, right)]:
        for row, got in zip(rows, splits(side, other, chosen, width)):
            mixed = {j for z, j in other.color.items() if (z in row) != (other.rep[j] in row)}
            assert got == (-1 if len(mixed) > 1 else next(iter(mixed), 0))


def all_small():
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for bits in product([0, 1], repeat=len(edges)):
            rows = [[] for _ in range(n)]
            for (i, j), use in zip(edges, bits):
                if use:
                    rows[i].append(j)
            if len({j for out in rows for j in out}) != n-1:
                continue
            yield {"children": rows, "labels": [None if row else v for v, row in enumerate(rows)]}


def random_graph(rng):
    n = rng.randrange(1, 38)
    rows = [[] for _ in range(n)]
    prob = rng.choice([0, 0.02, 0.1, 0.6])
    for j in range(1, n):
        parent = rng.randrange(j)
        for i in range(j):
            if i == parent or rng.random() < prob:
                rows[i].append(j)
    labels = rng.sample(range(max(12, sum(not r for r in rows))), sum(not r for r in rows))
    return {"children": rows, "labels": [None if row else labels.pop() for row in rows]}


def components(edges, lost):
    sets = {i: {i} for i in range(1, 9) if i not in lost}
    for a, b in edges:
        b += 4
        if a in sets and b in sets:
            group = sets[a] | sets[b]
            for w in group:
                sets[w] = group
    return sets


def check_certificate(rng):
    for trial in range(400):
        edges = list(product(range(1, 5), repeat=2))
        rng.shuffle(edges)
        if trial:
            edges = edges[:rng.randrange(17)]
        x = SimpleNamespace(rep=range(4), order=edges, color={z: z[0] for z in edges})
        y = SimpleNamespace(rep=range(4), color={z: z[1] for z in edges})
        sparse = certificate(x, y)
        for lost in combinations(range(1, 9), 2):
            assert components(edges, lost) == components(sparse, lost)


def reduction(xs, ys):
    # A coordinate reaches the matching right leaves and only the first guard.
    coords = [bit for bit in range(max(xs + ys).bit_length())
              if any(x >> bit & 1 for x in xs) and any(y >> bit & 1 for y in ys)]
    first = len(xs)+1
    start = first + len(coords)
    leaves = list(range(start, start+2+len(ys)))
    rows = [list(range(1, first)) + leaves]
    for x in xs:
        rows.append(leaves[:2] + [first+k for k, bit in enumerate(coords) if x >> bit & 1])
    for bit in coords:
        rows.append([start] + [start+2+j for j, y in enumerate(ys) if y >> bit & 1])
    labels = list(range(len(leaves)))
    a = dict(children=rows + [[] for _ in leaves], labels=[None]*start + labels)
    spine = [[k+1, first] for k in range(len(xs))]
    b = dict(children=spine + [list(range(first, first+len(leaves)))] + [[] for _ in leaves],
             labels=[None]*first + labels)
    common = Fraction(len(a["labels"]) + len(b["labels"]), 2) - distance(a, b)
    assert common == len(labels) + 1 + sum(all(x & y for y in ys) for x in xs)
    assert (common < len(labels) + first) == any(not x & y for x in xs for y in ys)


if __name__ == "__main__":
    rng = random.Random(759)
    check_certificate(rng)
    for a, b in product(all_small(), repeat=2):
        check_pair(a, b, 2)
    for _ in range(600):
        check_pair(random_graph(rng), random_graph(rng), rng.choice([1, 2, 3, 5, 64]))
        n = rng.randrange(1, 14)
        reduction([rng.randrange(32) for _ in range(n)], [rng.randrange(32) for _ in range(n)])
    tree = {"children": [[1, 2], [3, 4], [5, 6], [], [], [], []],
            "labels": [None, None, None, "a", "b", "c", "d"]}
    for order in [("c", "b", "a", "d"), ("b", "a", "c", "d"), ("x", "y", "z", "d")]:
        check_pair(tree, dict(tree, labels=[None]*3 + list(order)), 1)
    print("Certificate, split identifiers, keys, multiset distances and orthogonality tests pass.")
