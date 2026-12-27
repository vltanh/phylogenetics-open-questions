"""Recognition and approximation for the fixed-span cubic Vertex Cover profiles."""

from itertools import combinations, product
from random import Random
from sys import setrecursionlimit

from reduction import Instance, charge_sets, oracle
from solve import Network, triplet


def require(condition):
    if not condition:
        raise ValueError("Not a cubic cover profile")


def partition(points, close, size):
    blocks = {frozenset(y for y in points if x == y or close(x, y)) for x in points}
    require(blocks and all(len(c) == size for c in blocks))
    require(len(blocks) * size == len(points))
    return sorted(blocks, key=min)


def positions(points, has):
    """Pair scores in a binary tree count taxa outside the least common ancestor."""
    return {(x, y): sum(has(x, y, z) for z in points if z != x and z != y)
            for x in points for y in points if x != y}


def comb_orders(block, scores):
    # The final two leaves of a comb form the only cherry.
    order = sorted(block, key=lambda x: (max(scores[x, y] for y in block if x != y), x))
    yield order
    yield order[:-2] + order[:-3:-1]


def _decode(leaves, rows, copies, length):
    require(len(set(leaves)) == len(leaves) and all(type(x) is int and x >= 0 for x in leaves))
    require(all(a < b and a != c and b != c for a, b, c in rows))
    require(all({a, b, c} <= leaves for a, b, c in rows))

    def has(a, b, c):
        return triplet(a, b, c) in rows

    mobile = {x for x in leaves if any(
        all(has(x, y, z) and has(x, z, y) and has(y, z, x)
            for z in leaves if z != x and z != y) for y in leaves if x != y)}
    v, rest = divmod(len(mobile), 5 * copies)
    require(not rest and v >= 4 and v % 2 == 0)
    width = copies * v
    if length is None:
        length = 5 * (len(mobile) + width + 3) + 4
    fixed = leaves - mobile
    require(length >= 3 and len(fixed) == length * (2 * width + 1))
    score = positions(fixed, has)
    zones = partition(fixed, lambda x, y: score[x, y] >= len(fixed) - length, length)

    anchors, occupants = {}, {}
    for zone in zones:
        rep, second = sorted(zone)[:2]
        here = {x for x in mobile if has(rep, x, second) or has(second, x, rep)}
        require(here)
        m = min(here)
        index = {x: sum(has(x, m, y) for y in zone if x != y) for x in zone}
        require(len(set(index.values())) == length)
        anchors[rep] = sorted(zone, key=index.get)
        occupants[rep] = here
    common = [a for a, here in occupants.items() if here == mobile]
    require(len(common) == 1)
    root = common[0]
    outer = set(anchors) - {root}
    by_pair = {}
    for x in mobile:
        key = frozenset(a for a in outer if x in occupants[a])
        require(len(key) in (1, 2) and key not in by_pair)
        by_pair[key] = x
    require(all(frozenset({a}) in by_pair for a in outer))
    score = positions(outer, has)
    sides = partition(outer, lambda x, y: score[x, y] >= width, width)
    for left, right in product(*(comb_orders(s, score) for s in sides)):
        site = {(a, i, b): side[v * i + b] for a, side in enumerate((left, right))
                for i in range(copies) for b in range(v)}
        edges = [(a, b) for a, b in combinations(range(v), 2)
                 if frozenset({left[a], left[b]}) in by_pair]
        if any(sum(i in edge for edge in edges) != 3 for i in range(v)):
            continue
        data = Instance(v, edges, v, copies, length)
        name = {x: anchors[root if s is None else site[s]][i]
                for (s, i), x in data.static.items()}
        name.update({x: by_pair[frozenset({site[s]})] for s, x in data.helper.items()})
        for (a, i, e), x in data.edge.items():
            key = frozenset(site[a, i, b] for b in edges[e])
            if key not in by_pair:
                break
            name[x] = by_pair[key]
        else:
            if (set(name.values()) == leaves and
                    {triplet(name[i], name[j], name[k]) for i, j, k in data.triples()} == rows):
                return data, name
    raise ValueError("Unrecognized ordered blocks")


def decode(leaves, triples):
    """The alphabet consists of nonnegative integer names. Use a < b for ab|c."""
    return _decode(frozenset(leaves), frozenset(triples), 4, None)


def cover(v, edges):
    """Use a bipartition where possible and minimum remaining degree elsewhere."""
    neighbors = {x: set() for x in range(v)}
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    remaining = set(range(v))
    independent = set()
    while remaining:
        start = min(remaining)
        queue, color = [start], {start: 0}
        for x in queue:
            for y in sorted(neighbors[x]):
                if y not in color:
                    color[y] = 1 - color[x]
                    queue.append(y)
        component = set(color)
        remaining -= component
        if all(color[x] != color[y] for x in component for y in neighbors[x]):
            independent.update(x for x in component if color[x] == 0)
        else:
            while component:
                x = min(component, key=lambda y: (len(neighbors[y] & component), y))
                independent.add(x)
                component.remove(x)
                component -= neighbors[x]
    return set(range(v)) - independent


def rename(net, name):
    def label(x):
        return name.get(x, x)
    return Network(label(net.root), frozenset(label(a) for a in net.leaves),
                   tuple((label(a), label(b)) for a, b in net.arcs))


def approximate(leaves, triples):
    data, name = decode(leaves, triples)
    return rename(data.witness(cover(data.v, data.edges)), name)


def extract(data, net):
    """The input network must contain the reduction table using the original labels."""
    if net.level() > data.bound:
        return set(range(data.v))
    return charge_sets(data, net)


def check_rows(data):
    rng = Random(data.v)
    labels = rng.sample(range(100, 100 + 10 * len(data.leaves)), len(data.leaves))
    name = dict(zip(data.leaves, labels))
    leaves = frozenset(labels)
    rows = frozenset(triplet(name[i], name[j], name[k]) for i, j, k in data.triples())
    inferred, perm = _decode(leaves, rows, data.copies, data.length)
    witness = rename(inferred.witness(cover(inferred.v, inferred.edges)), perm)
    witness.check()
    assert witness.leaves == leaves
    query = oracle(witness)
    for _ in range(120):
        row = rng.sample(data.leaves, 3)
        actual = query(tuple(name[x] for x in row))
        assert all(triplet(name[i], name[j], name[k]) in actual for i, j, k in data.row(row))
    try:
        _decode(leaves, rows - {min(rows)}, data.copies, data.length)
    except ValueError:
        return
    raise AssertionError("Accepted a missing orientation")


def verify():
    setrecursionlimit(32000)
    complete = list(combinations(range(4), 2))
    bipartite = list(product(range(3), range(3, 6)))
    check_rows(Instance(4, complete, 4, 1, 3))
    check_rows(Instance(6, bipartite, 6, 1, 3))
    check_rows(Instance(4, complete, 4, 2, 3))
    # Enumerate all cubic graphs on six vertices, including odd cycles.
    for edges in combinations(combinations(range(6), 2), 9):
        if not all(sum(x in e for e in edges) == 3 for x in range(6)):
            continue
        c = cover(6, edges)
        assert all(a in c or b in c for a, b in edges)
        opt = min(k for k in range(7) if any(all(a in s or b in s for a, b in edges)
                  for s in combinations(range(6), k)))
        assert 92 * (120 + 4 * len(c) + 3) <= 95 * (120 + 4 * opt)
    data = Instance(2, [(0, 1)], 2)
    small = data.witness({1})
    assert len(extract(data, small)) == 1
    assert extract(data, data.witness()) == {0, 1}
    print("Relabelling, recognition, rounding and approximation checks passed.")


if __name__ == "__main__":
    verify()
