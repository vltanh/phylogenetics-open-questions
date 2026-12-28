"""Compile a finite network to two-literal clauses and verify the score translations."""

from itertools import combinations, product
from random import Random

from reduction import Network
from verify import topological_order
from verify_repair import bad_vertices, exact, switching_lists


def tracks(net, order):
    """Prefer a reachable labelled tip, then an arbitrary ordinary sink."""
    paths = {}
    for v in reversed(order):
        child = [u for u in net.children[v] if len(net.parents[u]) == 1]
        if not child:
            paths[v] = [v]
        else:
            u = max(child, key=lambda z: paths[z][-1] in net.states)
            paths[v] = [v] + paths[u]
    chosen = {v: path for v, path in paths.items() if len(net.parents[v]) == 2}
    assert sum(map(len, chosen.values())) == len(set().union(*chosen.values()))
    unanchored = {path[-1] for path in chosen.values() if path[-1] not in net.states}
    assert unanchored <= set(bad_vertices(net))
    return chosen


def flag(v, s, p):
    return 1 + p*v + s


def formula(net, paths, tags, p):
    """Return hard and soft rows in signed integer notation. A unit repeats its literal."""
    hard = []
    soft = []
    reverse = {}
    for v in range(len(net.parents)):
        for s, t in combinations(range(p), 2):
            hard.append((-flag(v, s, p), -flag(v, t, p)))
    for v, s in net.states.items():
        hard.append((flag(v, s, p), flag(v, s, p)))
    for r, path in paths.items():
        d = net.states.get(path[-1])
        a, b = net.parents[r]
        side, flip = tags[r]
        u = net.parents[r][side]
        if d is not None:
            soft.append((flag(a, d, p), flag(b, d, p)))
            if flip:
                hard.extend((flag(r, d, p), -flag(w, d, p)) for w in (a, b))
                reverse.update(dict.fromkeys(path[1:], d))
        for s in range(p):
            if s != d:
                soft.append((-flag(r, s, p), flag(u, s, p)))
    for v, ps in enumerate(net.parents):
        if len(ps) == 1:
            for s in range(p):
                a, b = (ps[0], v) if reverse.get(v) == s else (v, ps[0])
                soft.append((-flag(a, s, p), flag(b, s, p)))
    return hard, soft


def split(rows, n):
    """Give each occurrence its own fresh auxiliary variable above n."""
    result = []
    for z, (a, b) in enumerate(rows, n+1):
        result.extend([(a, z), (-z, b)])
    return result


def broken(rows, true):
    return sum(a not in true and b not in true for a, b in rows)


def truth(x, p):
    return {flag(v, i, p) * (1 if i == s else -1)
            for v, s in x.items() for i in range(p)}


def score(net, x):
    return sum(bool(ps) and all(x[u] != x[v] for u in ps)
               for v, ps in enumerate(net.parents))


def decode(net, order, tags, partial):
    x = partial.copy()
    for v in order:
        if x[v] is None:
            if not net.parents[v]:
                x[v] = 0
            else:
                x[v] = x[net.parents[v][tags.get(v, (0, 0))[0]]]
    return x


def good(net, paths, x):
    tags = {}
    for r, path in paths.items():
        a, b = net.parents[r]
        d = net.states.get(path[-1])
        if x[r] != d:
            tags[r] = (int(x[r] != x[a]), int(d not in (x[a], x[b])))
    return tags


def graph(arcs, states):
    net = Network()
    for v in range(1 + max(max(e) for e in arcs)):
        net.node(states.get(v))
    for a, b in arcs:
        net.arc(a, b)
    for v in topological_order(net):
        assert (len(net.parents[v]), len(net.children[v])) in {(0, 2), (1, 2), (2, 1), (1, 0)}
        assert (v in states) == (not net.children[v])
    return net


def compare(net, p, exhaust=True):
    order = topological_order(net)
    paths = tracks(net, order)
    missing = {r for r, path in paths.items() if path[-1] not in net.states}
    free = [v for v in order if v not in net.states]
    optimum = exact(list(switching_lists(net)), net.states, p)
    compiled = {}
    for tags in product(list(product(range(2), repeat=2)), repeat=len(paths)):
        compiled[tags] = formula(net, paths, dict(zip(paths, tags)), p)

    def evaluate(tags, x):
        hard, soft = compiled[tuple(tags[r] for r in paths)]
        assignment = truth(x, p)
        assert broken(hard, assignment) == 0
        return broken(soft, assignment)

    least = len(order)
    saw_reverse = False
    for values in product(range(p), repeat=len(free)):
        x = net.states | dict(zip(free, values))
        cost = score(net, x)
        least = min(least, cost)
        forced = good(net, paths, x)
        assert len(forced) <= cost + len(missing)
        saw_reverse |= any(r not in missing and t[1] for r, t in forced.items())
        # Tags on matching roots may collide arbitrarily with prescribed tags.
        for row in compiled:
            tags = dict(zip(paths, row))
            if all(tags[r] == t for r, t in forced.items()):
                assert evaluate(tags, x) == cost
        variants = [{r: (forced[r][0] if r in missing else side, 0) for r in paths}
                    for side in range(2)]
        assert sum(evaluate(tags, x) for tags in variants) <= 5*cost
    assert least == optimum

    rng = Random(113)
    least = len(order)
    if exhaust:
        options = product([None, *range(p)], repeat=len(free))
    else:
        options = [tuple(rng.choice([None, *range(p)]) for _ in free) for _ in range(256)]
    for values in options:
        x = net.states | dict(zip(free, values))
        assignment = truth(x, p)
        for row, (hard, soft) in compiled.items():
            tags = dict(zip(paths, row))
            if broken(hard, assignment):
                continue
            completed = decode(net, order, tags, x)
            fee = broken(soft, assignment)
            assert optimum <= score(net, completed) <= fee
            least = min(least, fee)
    if exhaust:
        assert least == optimum
    return saw_reverse


def universal(n, q):
    """Enumerate the bit family using binary polynomials in coefficient order."""
    q = min(n, q)
    if q == 0:
        yield 0
        return
    d = (n << q).bit_length()
    size = 1 << d

    def remainder(x, poly):
        while x.bit_length() >= poly.bit_length():
            x ^= poly << (x.bit_length() - poly.bit_length())
        return x

    def multiply(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
        return remainder(c, irreducible)

    irreducible = next(f for f in range(size, size * 2)
                       if all(remainder(f, g) for g in range(2, 2 << (d//2))))
    for x, y in product(range(size), repeat=2):
        value = 0
        for i in range(n):
            value |= (y & 1) << i
            y = multiply(x, y)
        yield value


def run():
    for n, q in [(0, 0), (3, 0), (1, 2), (3, 2), (6, 3), (6, 4)]:
        family = set(universal(n, q))
        for positions in combinations(range(n), min(q, n)):
            mask = sum(1 << i for i in positions)
            assert len({x & mask for x in family}) == 1 << len(positions)
    for a, b in product([-2, -1, 1, 2], repeat=2):
        for x, y in product([-1, 1], repeat=2):
            x0 = {x, 2*y}
            row = [(a, b)]
            for copies in [1, 3]:
                rows = split(row * copies, 2)
                assert len(set(rows)) == len(rows)
                choices = (x0 | {(i+3)*s for i, s in enumerate(z)}
                           for z in product([-1, 1], repeat=copies))
                assert min(broken(rows, t) for t in choices) == copies * broken(row, x0)
    basic = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6)]
    for states in product(range(2), repeat=3):
        assert compare(graph(basic, dict(zip([4, 5, 6], states))), 2)
    assert compare(graph(basic, {4: 0, 5: 1, 6: 2}), 3)
    stack = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (4, 6)]
    assert compare(graph(stack, {5: 0, 6: 1}), 2)
    chain = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6),
             (6, 7), (6, 4), (4, 8)]
    assert compare(graph(chain, {5: 1, 7: 0, 8: 1}), 2)
    blocked = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6),
               (6, 7), (6, 4), (5, 7), (5, 8), (4, 9), (7, 10)]
    assert compare(graph(blocked, {8: 0, 9: 1, 10: 1}), 2, exhaust=False)
    print("Partial labels, track reversals, tag collisions and bit families passed.")
