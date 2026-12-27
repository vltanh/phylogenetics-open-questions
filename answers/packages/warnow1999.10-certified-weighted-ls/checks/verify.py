from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product


@cache
def trees(leaves):
    """Enumerate rooted binary trees by unordered rooted bipartitions."""
    if len(leaves) == 1:
        return leaves
    anchor, *rest = leaves
    result = []
    for size in range(len(rest)):
        for part in combinations(rest, size):
            left = (anchor, *part)
            right = tuple(x for x in leaves if x not in left)
            result.extend(product(trees(left), trees(right)))
    return tuple(result)


def paths(rooted, outgroup):
    """Pair-by-edge path incidence and the internal splits of an unrooted tree."""
    adj = defaultdict(list)

    def attach(node, parent):
        vertex = node if isinstance(node, int) else len(adj) + outgroup + 1
        edge = len(adj) - 1
        adj[parent].append((vertex, edge))
        adj[vertex].append((parent, edge))
        if isinstance(node, tuple):
            for child in node:
                attach(child, vertex)

    adj[outgroup] = []
    attach(rooted, outgroup)
    incidence = {}
    for start in range(outgroup + 1):
        stack = [(start, -1, frozenset())]
        while stack:
            vertex, parent, path = stack.pop()
            if start < vertex <= outgroup:
                incidence[start, vertex] = path
            stack.extend(
                (child, vertex, path | {edge})
                for child, edge in adj[vertex] if child != parent
            )
    sides = {}
    for edge in range(len(adj) - 1):
        side = frozenset(
            x for x in range(outgroup) if edge in incidence[x, outgroup]
        )
        if 1 < len(side) < outgroup:
            sides[side] = edge
    return incidence, sides


def pair(a, b):
    return (min(a, b), max(a, b))


def cross_quartets(blocks):
    return tuple((pair(a, b), pair(c, d)) for a, b, c, d in product(*blocks))


def test_sharp_count():
    cases = 0
    for sizes in [(1, 1, 1, 1), (1, 2, 1, 2), (2, 2, 1, 2)]:
        blocks = []
        offset = 0
        for size in sizes:
            blocks.append(range(offset, offset + size))
            offset += size
        outgroup = offset - 1
        side = frozenset((*blocks[0], *blocks[1]))
        expected = min(sizes[:2]) * min(sizes[2:])
        quartets = cross_quartets(blocks)
        misses = []
        for rooted in trees(tuple(range(outgroup))):
            incidence, sides = paths(rooted, outgroup)
            count = sum(bool(incidence[p] & incidence[q]) for p, q in quartets)
            if side in sides:
                assert count == 0
            else:
                misses.append(count)
            cases += 1
        assert min(misses) == expected, (sizes, misses)
    return cases


def split_costs(d, w, leaves):
    a, b, c, e = leaves
    partitions = [
        (pair(a, b), pair(c, e)),
        (pair(a, c), pair(b, e)),
        (pair(a, e), pair(b, c)),
    ]
    s = [d[p] + d[q] for p, q in partitions]
    c = [1 / w[p] + 1 / w[q] for p, q in partitions]
    mean = sum(x / v for x, v in zip(s, c)) / sum(1 / v for v in c)
    boundary = sum((x - mean) ** 2 / v for x, v in zip(s, c))
    out = []
    for i in range(3):
        j, k = (m for m in range(3) if m != i)
        midpoint = (s[j] / c[j] + s[k] / c[k]) / (1 / c[j] + 1 / c[k])
        out.append((s[j] - s[k]) ** 2 / (c[j] + c[k]) if s[i] <= midpoint else boundary)
    return out


def solve(matrix, rhs):
    rows = [[*row, y] for row, y in zip(matrix, rhs)]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return [row[-1] for row in rows]


def refit(d, w, incidence):
    """Independent exact NNLS reference by enumeration of active edge sets."""
    pairs = tuple(incidence)
    edges = tuple(sorted(set().union(*incidence.values())))
    gram = {
        (e, f): sum((w[p] for p in pairs if {e, f} <= incidence[p]), F(0))
        for e, f in product(edges, repeat=2)
    }
    rhs = {e: sum((w[p] * d[p] for p in pairs if e in incidence[p]), F(0)) for e in edges}
    for size in range(len(edges), -1, -1):
        for active in combinations(edges, size):
            values = solve([[gram[e, f] for f in active] for e in active], [rhs[e] for e in active])
            if min(values, default=0) < 0:
                continue
            if any(sum(gram[e, f] * x for f, x in zip(active, values)) < rhs[e]
                   for e in edges if e not in active):
                continue
            return sum(
                w[p] * (d[p] - sum(x for e, x in zip(active, values) if e in incidence[p])) ** 2
                for p in pairs
            )
    raise AssertionError("each NNLS instance has an optimum")


def test_certificates():
    outgroup = 4
    incidence, sides = paths((((0, 1), 2), 3), outgroup)
    short = sides[frozenset((0, 1))]
    long = sides[frozenset((0, 1, 2))]
    w = {p: F(1 + sum(p) % 4) for p in incidence}
    d_star = {
        p: F(2 * (len(path) - (short in path)) + 4 * (long in path))
        for p, path in incidence.items()
    }
    d = dict(d_star)
    d[0, 2] += F(1, 250)
    r = refit(d, w, incidence)
    assert 0 < r <= w[0, 2] * F(1, 250) ** 2
    assert refit(d_star, w, incidence) == 0
    assert split_costs(d_star, w, (0, 1, 2, 3)) == [0, 0, 0]
    quartets = [(0, 2, 3, 4), (1, 2, 3, 4)]
    assert all(min(split_costs(d, w, q)[1:]) > r for q in quartets)
    assert min(split_costs(d, w, (0, 1, 2, 3))[1:]) <= r
    assert min(split_costs(d, w, (0, 1, 2, 4))[1:]) <= r
    results = []
    for rooted in trees(tuple(range(outgroup))):
        paths_t, sides_t = paths(rooted, outgroup)
        results.append((refit(d, w, paths_t), frozenset((0, 1, 2)) in sides_t))
    opt = min(cost for cost, _ in results)
    retained = [cost for cost, kept in results if kept]
    assert len(retained) == 3
    assert opt == min(retained)
    assert all(cost > r for cost, kept in results if not kept)
    unit = {p: F(1) for p in incidence}
    positive = {p: x + (short in incidence[p]) for p, x in d_star.items()}
    for q in combinations(range(outgroup + 1), 4):
        costs = sorted(split_costs(positive, unit, q))
        assert costs[0] == 0
        assert costs[1] == costs[2] >= F(4, 3)
    assert min(sorted(split_costs(positive, unit, q))[1]
               for q in combinations(range(outgroup + 1), 4)) == F(4, 3)
    return len(results)


if __name__ == "__main__":
    print(f"Sharp transversal counts checked on {test_sharp_count()} binary trees.")
    print(f"Weighted least-squares pruning checked against {test_certificates()} exact topology fits.")
