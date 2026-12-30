"""Cross-check the duplicated-tree recurrence by independent leaf-copy assignments."""

from functools import cache
from itertools import product

from reduction import build
from verify import scores, topological_order


@cache
def colours(t):
    if isinstance(t, int):
        return frozenset([t])
    return colours(t[0]) | colours(t[1])


@cache
def size(t):
    return 1 if isinstance(t, int) else size(t[0]) + size(t[1])


@cache
def copy_table(t, mask, p):
    """Conditional costs in one copy after discarding unused leaves."""
    if mask == 0:
        return [0]*p
    if isinstance(t, int):
        return [int(i != t) for i in range(p)]
    a, b = t
    left = copy_table(a, mask % (1 << size(a)), p)
    right = copy_table(b, mask >> size(a), p)
    subtotal = [x+y for x, y in zip(left, right)]
    return [min(x, min(subtotal)+1) for x in subtotal]


@cache
def duplicated(t, a, b, p):
    """Cost below a pair of parent labels in the two copies."""
    if isinstance(t, int):
        return int(t not in (a, b))
    return min((a != u) + (b != v) + duplicated(t[0], u, v, p) + duplicated(t[1], u, v, p)
               for u, v in product(range(p), repeat=2))


@cache
def price(t, a, b, p):
    return min((a != u) + (b != v) + duplicated(t, u, v, p)
               for u, v in product(range(p), repeat=2))


def compare(t, p):
    full = (1 << size(t)) - 1
    seen = colours(t)
    for a, b in product(range(p), repeat=2):
        cost = price(t, a, b, p)
        assert cost == min(copy_table(t, mask, p)[a] + copy_table(t, full-mask, p)[b]
                           for mask in range(full+1))
        missing = len(seen - {a, b})
        assert missing <= cost
        if len(seen) <= 2:
            assert cost == missing
        else:
            assert (1 + len(seen))**2 <= 16**cost
        if isinstance(t, int):
            assert cost == min((x != z) + (z != t) for x in (a, b) for z in range(p))
        for c, d in product(range(p), repeat=2):
            assert price(t, c, d, p) <= cost + 2
            if (a not in seen or a == c) and (b not in seen or b == d):
                assert price(t, c, d, p) <= cost


def branch(trees, p):
    """Incident parents may be shared by small and large descendant trees."""
    active = [(a, b, t) for a, b, t in trees if len(colours(t)) > 2]
    upper = [(0, 3, 2, 1), (2, 0, 4, 4), (1, 1, 2, 1)]
    options = list(product(range(p), repeat=len(upper)))

    def ordinary(x):
        return sum(u[a] for u, a in zip(upper, x)) + (x[0] != x[1]) + (x[0] != x[2])

    def light(x):
        return ordinary(x) + sum(len(colours(t) - {x[a], x[b]})
                                 for a, b, t in trees if len(colours(t)) <= 2)

    def cost(x):
        return ordinary(x) + sum(price(t, x[a], x[b], p) for a, b, t in trees)

    best = min(options, key=cost)
    k = cost(best)
    pins = [(v, [None, *colours(t)]) for a, b, t in active for v in (a, b)]
    value = float("inf")
    branches = 0
    for values in product(*(menu for _, menu in pins)):
        branches += 1
        legal = [x for x in options if light(x) <= k and all(
            s is None or x[v] == s for (v, _), s in zip(pins, values))]
        if legal:
            score = min(map(light, legal))
            # Include adversarial ties.
            value = min(value, max(cost(x) for x in legal if light(x) == score))
    assert branches <= 16**k and value == k
    for x in options:
        for y in options:
            assert cost(y) + light(x) <= cost(x) + light(y) + 2*len(active)


def evidence(net, order, selected, weight):
    """Sum the binary likelihood numerator on the suppressed display."""
    table = {}
    for v in reversed(order):
        children = [table[u] for u in net.children[v] if selected.get(u, v) == v and u in table]
        if v in net.states:
            table[v] = [int(net.states[v] == i) for i in (0, 1)]
        elif len(children) == 1:
            table[v] = children[0]
        elif children:
            a, b = children
            table[v] = [(weight*a[i] + a[1-i]) * (weight*b[i] + b[1-i]) for i in (0, 1)]
    return sum(table[order[0]])


def run():
    for n in (2, 3, 4):
        for a, b, c in product(range(n), repeat=3):
            for t in [a, (a, (b, c)), ((a, b), (c, b))]:
                compare(t, n)
    for t in [((0, 1), (2, 3)), ((0, 2), (1, 3)), (1, (2, (2, (0, 1))))]:
        compare(t, 4)
        branch([(0, 1, t), (0, 2, (1, 0)), (1, 2, ((0, 2), (1, 0)))], 4)

    net = build(3, [(0, 1), (1, 2), (2, 0)])
    order = topological_order(net)
    retics = [w for w in order if len(net.parents[w]) == 2]
    leaves = len(net.states)
    internal = leaves - 1
    arcs = 2 * internal
    factor = 7
    weight = 1 + factor * (1 << internal)
    pairs = []
    for choice in product(*(net.parents[v] for v in retics)):
        selected = dict(zip(retics, choice))
        c, _ = scores(net, order, selected)
        z = evidence(net, order, selected, weight)
        assert weight**(arcs-c) <= z <= 2**internal * weight**(arcs-c)
        pairs.append((c, z))
    assert len(set(c for c, _ in pairs)) > 1
    for c, z in pairs:
        assert all(c >= d or z > factor*w for d, w in pairs)
    print("Leaf-copy partitions, parent menus and likelihood bounds passed.")
