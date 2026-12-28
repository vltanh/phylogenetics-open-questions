"""Gap-free approximation scheme and optional short-strip improvement."""

from collections import defaultdict

from forest import fixed, forest
from network import Result, normalize


def strips(net, h, r):
    """Classify vertices by band and the first component in that band."""
    assert h >= 1 and 0 <= r < h
    band = [(d + r) // h for d in net.depth]
    pins = {v for v in net.V if (net.depth[v] + r) % h in (0, h - 1)}
    colour = {}
    cells = defaultdict(list)
    for v in net.V:
        b = net.tag[v]
        if v == b:
            u = net.parent(b, 0)
            colour[v] = b if u is None or band[u] != band[v] else colour[u]
        else:
            colour[v] = colour[b] if band[b] == band[v] else b
        cells[band[v], colour[v]].append(v)
    return pins, tuple(cells.values())


def repair(net, data, current, h, r):
    """Choose one switching per cell, common to its sites."""
    pins, cells = strips(net, h, r)
    frozen = {v: current.words[v] for v in pins}
    words = [None] * len(net.V)
    bits = [0] * len(net.V)
    total = 0
    for nodes in cells:
        best = None
        for choice in net.choices(nodes, {}):
            cost, assignment = forest(net, data, nodes, choice, frozen)
            if best is None or cost < best[0]:
                best = cost, assignment, choice
        total += best[0]
        for v in nodes:
            words[v], bits[v] = best[1][v], best[2].get(v, 0)
    out = Result(total, tuple(bits), tuple(words)).check(net, data)
    assert total <= current.cost and all(out.words[v] == frozen[v] for v in pins)
    return out


def check_gapfree(net, data):
    data.check(net)
    for col in data.columns:
        for v in net.V:
            if v in net.tips:
                assert col[v].bit_count() == 1
            else:
                assert col[v] == (1 << data.p) - 1


def descent(net, data, h, start=None, a=None):
    """Use the best strict improvement. With parameter a, stop at the proven bound."""
    assert h >= 1
    x = fixed(net, data) if start is None else start.check(net, data)
    if x.cost == 0:
        return x
    if a is not None:
        net.binary()
        assert all(len(cs) >= 2 or b in net.tips for b, cs in net.exits.items())
        check_gapfree(net, data)
        assert h >= 6 * (4 * net.level + 1) * (2 * a + 1) and a >= 1
        gap_bound = a * x.cost
    if h > max(net.depth) + 2:
        return repair(net, data, x, h, 1)
    while x.cost:
        y = x
        for r in range(h):
            candidate = repair(net, data, x, h, r)
            if candidate.cost < y.cost:
                y = candidate
        if x.cost == y.cost:
            break
        x = y
        if a is not None:
            gap_bound //= 2 * a + 1
            if gap_bound == 0:
                break
    return x


def scheme(net, data, a):
    """A (1 + 1/a) approximation for prescribed symbols at all leaves."""
    check_gapfree(net, data)
    assert isinstance(a, int) and a >= 1
    small, keep, lift = normalize(net)
    h = 6 * (4 * small.level + 1) * (2 * a + 1)
    result = descent(small, data.project(keep), h, a=a)
    return lift(result).check(net, data)
