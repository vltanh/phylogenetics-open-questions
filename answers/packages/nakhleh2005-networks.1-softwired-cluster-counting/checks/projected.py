"""Binary temporal realization of the projected counting construction."""
from itertools import product
from verify import Network, topological_order


def ports(x, clauses):
    if x < 1 or any(len(c) != 3 or any(not 1 <= abs(l) <= x for l in c)
                    for c in clauses):
        raise ValueError("Use signed literals from 1 through x and three literals per clause")
    tests = [(i, -i, i, -i) for i in range(1, x + 1)]
    tests += [(0, *clause) for clause in clauses]
    return tests * 2


def construct(x, observed, clauses, *, markers=None):
    """Return a network, the lamp row length and the marker count."""
    if any(not 1 <= v <= x for v in observed):
        raise ValueError("Projected variable outside the formula")
    tests = ports(x, clauses)
    t = 2 * x + 2
    q = 2 + len(observed) + len(tests)*t if markers is None else markers
    if q < 0:
        raise ValueError("Negative marker count")
    gap = 4 * (q + len(tests)*(t+4) + len(observed) + x + 1)
    net = Network({}, {}, {})

    def vertex(time, children=(), label=None):
        k = str(len(net.children))
        net.times[k] = time
        net.children[k] = list(children)
        if label is not None:
            net.leaves[k] = label
        return k

    def leaf(name):
        return vertex(5*gap, label=name)

    def fan(items):
        items = list(items)
        root = items.pop()
        while items:
            nxt = items.pop()
            root = vertex(min(net.times[root], net.times[nxt])-1, [root, nxt])
        return root

    feeds = {i: [] for i in range(-x, x+1)}
    for i, v in enumerate(observed):
        feeds[v].append(leaf(f"v{i}"))
    arms = {}
    for e in range(len(tests)):
        lamps = [vertex(4*gap, [leaf(f"lamp{e}.{k}")]) for k in range(t)]
        for b in range(2):
            outlets = [vertex(4*gap, lamps[k:k+2]) for k in range(0, t, 2)]
            arms[e, b] = vertex(3*gap, [fan(outlets)])
    half = len(tests)//2
    for e, row in enumerate(tests[:half]):
        for k, literal in enumerate(row):
            b = k//2
            feeds[literal].append(vertex(3*gap, [arms[e, b], arms[e+half, b]]))
    signals = {i: vertex(2*gap, [fan(feeds[i])]) for i in feeds if i}
    tags = [vertex(k+1, [leaf(f"marker{k}")]) for k in range(q)]
    sides = []
    for side in range(2):
        ends = [vertex(2*gap, [signals[i], signals[-i]]) for i in range(1, x+1)]
        ends.append(leaf(f"anchor{side}"))
        if not side and feeds[0]:
            ends.append(fan(feeds[0]))
        top = fan(ends)
        for k in reversed(range(q)):
            top = vertex(k+1, [top, tags[k]])
        sides.append(top)
    vertex(0, sides)
    return net, t, q


def check_structure(net):
    order = topological_order(net)
    parents = net.parents
    assert len(set(net.leaves.values())) == len(net.leaves)
    assert len({net.times[l] for l in net.leaves}) == 1
    depth = {}
    for i, v in enumerate(order):
        a = len(parents[v])
        b = len(net.children[v])
        assert b == len(set(net.children[v]))
        if not i:
            assert (a, b) == (0, 2)
        elif v in net.leaves:
            assert (a, b) == (1, 0)
        else:
            assert (a, b) in {(1, 2), (2, 1)}
        depth[v] = int(a == 2) + max((depth[p] for p in parents[v]), default=0)
        assert depth[v] <= 3
        for p in parents[v]:
            if a == 2:
                assert len(parents[p]) < 2 and net.times[p] == net.times[v]
            else:
                assert net.times[p] < net.times[v]


def projections(x, observed, clauses):
    """Truth-table oracle for the specified projection."""
    result = set()
    for bits in product(range(2), repeat=x):
        if all(any(bits[abs(i)-1] == (i > 0) for i in clause) for clause in clauses):
            result.add(tuple(bits[v-1] for v in observed))
    return result


def row_count(x, observed, clauses, t):
    """Count the union of output boxes separately for each visible prefix."""
    from collections import defaultdict
    tests = ports(x, clauses)
    boxes = defaultdict(set)
    for bits in product(range(2), repeat=2*x):
        a = {i: bits[i-1] for i in range(1, x+1)}
        a.update({-i: bits[x+i-1] for i in range(1, x+1)})
        a[0] = 0
        mask = []
        for row in tests:
            values = {a[v] for v in row}
            mask.append(next(iter(values)) if len(values) == 1 else None)
        boxes[tuple(a[i] for i in observed)].add(tuple(mask))

    def size(group, j):
        if not group:
            return 0
        if j == len(tests):
            return 1
        shared = [row for row in group if row[j] is None]
        if len(shared) == len(group):
            return (1 << t) * size(shared, j+1)
        mixed = ((1 << t) - 2) * size(shared, j+1)
        return mixed + sum(size([row for row in group if row[j] in (None, b)], j+1)
                           for b in (0, 1))
    return sum(size(group, 0) for group in boxes.values())
