"""Independent switching, state, bridge, compression and layer checks."""

from collections import Counter
from itertools import product
from random import Random

from network import Block, Network, alignment, normalize
from solve import compress, exact, partition, transfer
from forest import certificate, fixed, search
from scheme import descent, repair, scheme, strips


rng = Random(73)
quartet = Network([(), (0,), (0,), (2,), (2,), (3,), (3, 4), (4,), (6,)])
conflict = alignment(quartet, 2, {1: [0, 0], 5: [1, 0], 7: [0, 1], 8: [1, 1]})


def switches(net):
    return product(*(range(max(len(ps), 1)) for ps in net.pa))


def fitch(net, data, bits):
    """Intersect or unite child sets on the actual selected tree."""
    children = [[] for _ in net.V]
    for v in net.V[1:]:
        children[net.pa[v][bits[v]]].append(v)
    total = 0
    for col, w in zip(data.columns, data.weights):
        masks = list(col)
        for v in reversed(net.V):
            if v not in net.tips:
                assert masks[v] == (1 << data.p) - 1
            for u in children[v]:
                common = masks[v] & masks[u]
                if common:
                    masks[v] = common
                else:
                    masks[v] |= masks[u]
                    total += w
    return total


def exhaustive(net, data, pins=None):
    """Enumerate every admissible single-site assignment per switching."""
    pins = pins or {}
    best = None
    for bits in switches(net):
        cost = 0
        for i, (col, w) in enumerate(zip(data.columns, data.weights)):
            allowed = [[a for a in range(data.p) if col[v] >> a & 1 and
                        (v not in pins or pins[v][i] == a)] for v in net.V]
            cost += w * min(sum(row[v] != row[net.pa[v][bits[v]]] for v in net.V[1:])
                            for row in product(*allowed))
        if best is None or cost < best:
            best = cost
    return best


def check_partition(net):
    """Delete each edge independently and compare reachability with tags."""
    for v in net.V:
        for u in net.pa[v]:
            seen = {u}
            todo = [u]
            while todo:
                i = todo.pop()
                for j in net.adj[i]:
                    if {i, j} != {u, v} and j not in seen:
                        seen.add(j)
                        todo.append(j)
            assert (v in seen) == (net.tag[u] == net.tag[v])


def check_strips(net):
    for b, nodes in net.parts.items():
        assert max(Counter(net.depth[u] for u in nodes).values()) <= 2 * (net.level + 1)
        if len(nodes) > 1:
            assert min(sum(net.tag[v] == b for v in net.adj[u]) for u in nodes) >= 2
    for h in range(1, 8):
        pinned = Counter()
        for r in range(h):
            pins, zones = strips(net, h, r)
            pinned.update(pins)
            lookup = {v: j for j, zone in enumerate(zones) for v in zone}
            assert set(lookup) == set(net.V) and sum(map(len, zones)) == len(net.V)
            for zone in zones:
                assert len(zone) <= 2 * (net.level + 1) * (2 ** h - 1)
                for v in zone:
                    for u in net.pa[v]:
                        if lookup[u] != lookup[v]:
                            assert u in pins and v in pins
        assert all(pinned[v] == min(h, 2) for v in net.V)


def random_net():
    slots = [0, 0]
    parents = [()]
    retics = 0
    for _ in range(rng.randrange(2, 13)):
        v = len(parents)
        first = rng.choice(slots)
        slots.remove(first)
        second = list(set(slots) - {first})
        if second and retics < 4 and rng.randrange(2):
            other = rng.choice(second)
            slots.remove(other)
            parents.append((first, other))
            retics += 1
            slots.append(v)
        else:
            parents.append((first,))
            slots.extend([v, v])
    parents.extend((v,) for v in slots)
    return Network(parents)


def simulate(net, width, p, gaps):
    rows = {}
    for v in net.tips:
        row = []
        for _ in range(width):
            if gaps and rng.randrange(3) == 0:
                row.append(None if rng.randrange(2) else (rng.randrange(p), rng.randrange(p)))
            else:
                row.append(rng.randrange(p))
        rows[v] = row
    return alignment(net, p, rows, [rng.randrange(1, 9) for _ in range(width)])


def check_switches(net, data, gaps):
    oracle = {bits: fitch(net, data, bits) for bits in switches(net)}
    for bits in oracle:
        assert fixed(net, data, bits).cost == oracle[bits]
    opt = min(oracle.values())
    assert exact(net, data).cost == opt
    reduced, ids, lift = normalize(net)
    comp = exact(reduced, data.project(ids))
    assert lift(comp).check(net, data).cost == opt
    for bits in oracle:
        assert fitch(reduced, data.project(ids), tuple(bits[i] for i in ids)) == oracle[bits]
    for v in net.V:
        if len(net.pa[v]) == 2:
            b = rng.randrange(2)
            answer = exact(net, data, {v: b})
            assert answer.cost == min(val for bits, val in oracle.items() if bits[v] == b)
    for width in (1, 2):
        c = certificate(net, data, width)
        assert c.lower <= opt <= c.refined.cost <= c.lower + sum(c.tension)
        for budget in (0, 1, 3):
            out = search(net, data, width, limit=budget)
            assert out.lower <= opt <= out.solution.cost
        out = search(net, data, width)
        assert out.lower == out.solution.cost == opt
    if not gaps:
        out = scheme(net, data, 2)
        assert 2 * out.cost <= 3 * opt
    h = rng.randrange(1, 6)
    out = descent(net, data, h)
    assert opt <= out.cost <= fixed(net, data).cost
    assert all(repair(net, data, out, h, r).cost == out.cost for r in range(h))


def check_transform():
    for p, b in product(range(1, 5), range(5)):
        w = tuple(rng.randrange(0, 5) for _ in range(b))
        words = list(product(range(p), repeat=b))
        vals = [rng.randrange(12) for _ in words]
        direct = [min(t + sum(c for a, b, c in zip(x, y, w) if a != b)
                      for t, y in zip(vals, words)) for x in words]
        assert transfer(vals, p, w) == direct


def check_conflicts():
    assert quartet.level == 1 and quartet.exits[2] == [5, 7, 8]
    assert certificate(quartet, conflict).lower == partition(quartet, conflict, [[1], [0]])[0] == 2
    assert certificate(quartet, conflict).tension[6] == 1
    assert partition(quartet, conflict, [[0, 1]])[0] == exhaustive(quartet, conflict) == 3
    out = search(quartet, conflict, limit=1)
    assert (out.lower, out.solution.cost) == (2, 3)
    assert search(quartet, conflict).lower == 3
    for weights in ((0, 0), (0, 17), (19, 0)):
        data = Block(conflict.p, conflict.columns, weights)
        opt = exhaustive(quartet, data)
        assert opt == sum(weights) == exact(quartet, data).cost
        assert scheme(quartet, data, 1).cost == search(quartet, data).lower == opt
    for a, b, c, d in product(range(4), repeat=4):
        data = alignment(quartet, 2, {v: [z // 2, z % 2]
                                       for v, z in zip((1, 5, 7, 8), (a, b, c, d))})
        answer = exact(quartet, data)
        assert answer.cost == exhaustive(quartet, data)
        assert search(quartet, data).lower == answer.cost
        for r in range(3):
            pins, _ = strips(quartet, 3, r)
            expected = exhaustive(quartet, data, {v: answer.words[v] for v in pins})
            assert repair(quartet, data, answer, 3, r).cost == expected
    for _ in range(20):
        data = Block(2, tuple(tuple(rng.choice((1, 2, 3)) for _ in quartet.V)
                              for _ in range(3)), (1, 3, 2))
        assert exhaustive(quartet, data) == exact(quartet, data).cost == search(quartet, data).lower
        out = fixed(quartet, data)
        for r in range(5):
            pins, _ = strips(quartet, 5, r)
            expected = exhaustive(quartet, data, {v: out.words[v] for v in pins})
            assert repair(quartet, data, out, 5, r).cost == expected


def check_loss():
    net = quartet
    def price(row, bits):
        return sum(row[v] != row[net.pa[v][bits[v]]] for v in net.V[1:])
    for row in product(range(2), repeat=len(net.V)):
        for s in switches(net):
            cost = price(row, s)
            for t in switches(net):
                assert price(row, t) <= (net.level + 1) * cost
                for _ in range(3):
                    y = [row[v] if v in net.tips else rng.randrange(2) for v in net.V]
                    alt = price(y, t)
                    delta = sum(row[v] != y[v] for v in net.V)
                    touched = {net.tag[v] for v in net.V if row[v] != y[v]}
                    assert len(touched) <= 2 * (cost + alt)
                    assert delta <= (4 * net.level + 1) * (cost + alt)
                    h = rng.randrange(1, 9)
                    patched = 0
                    for r in range(h):
                        pins, _ = strips(net, h, r)
                        patched += price([row[v] if v in pins else y[v] for v in net.V], t)
                    assert patched <= h * alt + 6 * delta


def check_sizes():
    tail = 103
    long = Network([()] + [(v,) for v in range(tail)] +
                   [tuple(tail + u for u in ps) for ps in quartet.pa[1:]] +
                   [(v,) for v in range(tail)])
    rows = {v: ([0, 0] if v - tail not in quartet.tips else
                [col[v - tail].bit_length() - 1 for col in conflict.columns]) for v in long.tips}
    data = alignment(long, 2, rows, (1, 2 ** 75))
    assert max(long.depth) >= 90 and len(normalize(long)[1]) == len(long.V)
    assert scheme(long, data, 1).cost == exact(long, data).cost == 2 ** 75 + 2
    parents = [()]
    tips = []
    for _ in range(45):
        root = len(parents) - 1
        parents.extend([(root,), (root,), (root + 1,), (root + 2,),
                        (root + 1, root + 2), (root + 5,)])
        tips.extend((root + 3, root + 4))
    tips.append(len(parents) - 1)
    nested = Network(parents)
    rows = {v: [a, 1 - a, None] * 320 for v, a in zip(tips, (i % 2 for i in range(len(tips))))}
    many = alignment(nested, 2, rows)
    assert nested.level == 1 and len(compress(many)[0].columns) == 1
    assert exact(nested, many).cost == exact(nested, many.take([0])).cost * 640
    check_strips(nested)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check_transform()
    check_conflicts()
    check_loss()
    check_sizes()
    unary = Network([(), (0,), (1,), (1,), (2,), (2, 4), (4, 5), (6,)])
    root = Network([(), (0,), (0, 1), (1, 2), (3,)])
    serial = Network([(), (0,), (0, 1), (1, 2), (3,), (4,), (4, 5), (5, 6), (7,)])
    for net in [Network([()]), quartet, root, unary, serial] + [random_net() for _ in range(85)]:
        check_partition(net)
        check_strips(normalize(net)[0])
        for gaps in (False, True):
            data = simulate(net, rng.randrange(5), rng.randrange(1, 4), gaps)
            check_switches(net, data, gaps)
    print("Switching, word, certificate, bypass, layer and approximation checks passed.")


if __name__ == "__main__":
    main()
