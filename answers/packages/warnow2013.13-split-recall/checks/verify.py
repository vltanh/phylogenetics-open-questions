"""Exact finite checks for split separation and the supplied-family estimator."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, log, prod


def shape(p, r, h, bits):
    graph = defaultdict(set)
    leaves = {}

    def edge(u, v):
        graph[u].add(v)
        graph[v].add(u)

    def marker(position, label, address):
        node = ('block', position, address)
        if len(address) == h:
            leaves[node] = (label, address)
        else:
            for bit in (0, 1):
                child = marker(position, label, (*address, bit))
                edge(node, child)
        return node

    last = p + 2 * r + 1
    for i in range(last):
        edge(('spine', i), ('spine', i + 1))
    for i in range(p + 4):
        node = ('core', i)
        leaves[node] = node
        i_spine = 0 if i < 2 else last if i >= p + 2 else r + i - 1
        edge(('spine', i_spine), node)
    for j, choice in enumerate(bits):
        for right in (0, 1):
            i = j + 1 + (r + p) * right
            node = marker(i, (j, choice ^ right), ())
            edge(('spine', i), node)
    return graph, leaves


def side_after_cut(graph, leaves, cut):
    todo = [('core', 0)]
    visited = set(todo)
    while todo:
        u = todo.pop()
        for v in graph[u]:
            if v not in visited and {u, v} != cut:
                visited.add(v)
                todo.append(v)
    return frozenset(leaves[u] for u in visited if u in leaves)


def check_split_family(p, r, h):
    all_central = set()
    for bits in product((0, 1), repeat=r):
        graph, leaves = shape(p, r, h, bits)
        assert all(len(graph[u]) == (1 if u in leaves else 3) for u in graph)
        n = p + 4 + 2 * r * 2**h
        assert len(leaves) == n
        assert sum(map(len, graph.values())) == 2 * (len(graph) - 1)
        central = {side_after_cut(graph, leaves, {('spine', i), ('spine', i + 1)})
                   for i in range(r, r + p + 1)}
        all_splits = {side_after_cut(graph, leaves, {u, v})
                      for u in graph for v in graph[u]
                      if u not in leaves and v not in leaves}
        assert len(all_splits) == n - 3
        assert len(central) == p + 1
        assert len(all_splits - central) == 2 * r * 2**h
        assert not (all_central & central)
        all_central.update(central)
        for split in central:
            assert all((((j, bit), (0,) * h) in split) for j, bit in enumerate(bits))


def depth_tree(h):
    vertices = [address for level in range(h + 1) for address in product((0, 1), repeat=level)]
    return vertices, [v for v in vertices if len(v) == h]


def joint_boundary(h, theta):
    vertices, leaves = depth_tree(h)
    joint = defaultdict(Fraction)
    for spins in product((-1, 1), repeat=len(vertices)):
        spin = dict(zip(vertices, spins))
        probability = Fraction(1, 2)
        for vertex in vertices[1:]:
            probability *= (1 + theta * spin[vertex] * spin[vertex[:-1]]) / 2
        joint[spins[0], tuple(spin[leaf] for leaf in leaves)] += probability
    assert sum(joint.values()) == 1
    return joint


def check_statistical_formula(h, theta):
    joint = joint_boundary(h, theta)
    marginal = defaultdict(Fraction)
    for (_, boundary), probability in joint.items():
        marginal[boundary] += probability
    second_moment = sum(sum(z)**2 * q for z, q in marginal.items())
    expected_second = 2**h * (1 + sum(2**(i-1) * theta**(2*i) for i in range(1, h+1)))
    assert second_moment == expected_second
    mean = sum(root * sum(z) * q for (root, z), q in joint.items())
    assert mean == (2 * theta)**h
    info = sum(float(q) * log(float(2 * q / marginal[z]))
               for (_, z), q in joint.items())
    rate = 2 * theta**2
    factor = 1 + (1-theta**2)/12 * sum(rate**i for i in range(h))
    assert info <= log(2) * float(rate**h) + 1e-12
    assert info * float(factor) <= float(rate**h) + 1e-12


def check_rounding(rho, n):
    r = 0
    while 2**r < 8 / rho:
        r += 1
    if n < 16 * r / rho:
        return
    h = 0
    while 2**(h + 1) <= rho * n / (16 * r):
        h += 1
    m = 2 * r * 2**h
    assert m <= rho * (n - 3) / 2
    assert rho * n / (32 * r) <= 2**h
    assert n - 4 - m >= 0
    assert Fraction(2, 1) / (rho * 2**r) <= Fraction(1, 4)



def full_vertex_law(p, r, h, bits, pi, transition):
    graph, leaves = shape(p, r, h, bits)
    root = ('spine', 0)
    nodes = [root]
    parent = {}
    for u in nodes:
        for v in graph[u]:
            if v != parent.get(u):
                parent[v] = u
                nodes.append(v)
    assert set(nodes) == set(graph) and len(nodes) == len(graph)
    names = [('core', a) for a in range(p+4)] + [
        ((j, b), path) for j in range(r) for b in (0, 1)
        for path in product((0, 1), repeat=h)]
    indices = {leaf: nodes.index(v) for v, leaf in leaves.items()}
    edges = [(nodes.index(u), nodes.index(v)) for v, u in parent.items()]
    law = defaultdict(Fraction)
    for x in product(range(len(pi)), repeat=len(nodes)):
        prob = pi[x[0]] * prod(transition[x[u]][x[v]] for u, v in edges)
        law[tuple(x[indices[label]] for label in names)] += prob
    assert sum(law.values()) == 1
    return law


def check_marginal(p, r, h, pi, transition, theta=None):
    states = range(len(pi))

    @cache
    def block(z, y):
        if len(y) == 1:
            return transition[z][y[0]]
        w = len(y)//2
        return sum(transition[z][v] * block(v, y[:w]) * block(v, y[w:]) for v in states)

    last = p + 2*r + 1
    core_positions = (0, 0, *range(r+1, r+p+1), last, last)
    spine = {c: pi[c[0]] * prod(transition[u][v] for u, v in zip(c, c[1:]))
             for c in product(states, repeat=last+1)}
    assert sum(spine.values()) == 1

    @cache
    def spine_core(c, y):
        return spine[c] * prod(transition[c[i]][x] for i, x in zip(core_positions, y))

    common = {}
    for bits in product((0, 1), repeat=r):
        law = full_vertex_law(p, r, h, bits, pi, transition)
        width = 2**h
        slots = [j+1+(b ^ bits[j])*(r+p) for j in range(r) for b in (0, 1)]
        kl = 0.
        for y, prob in law.items():
            core = y[:p+4]
            blocks = [y[i:i+width] for i in range(p+4, len(y), width)]
            conditional = sum(spine_core(c, core) * prod(block(c[i], w)
                              for i, w in zip(slots, blocks)) for c in spine)
            assert prob == conditional
            q = sum(spine_core(c, core) for c in spine) * prod(
                sum(pi[z] * block(z, w) for z in states) for w in blocks)
            assert common.setdefault(y, q) == q
            if prob:
                assert q > 0
                kl += float(prob) * log(float(prob / q))
        assert sum(common.values()) == 1
        if theta is None:
            continue
        rate = 2*theta**2
        factor = 1 + (1-theta**2)/12 * sum(rate**i for i in range(h))
        assert kl <= 2*r*float(theta**2*rate**h) * min(log(2), 1/float(factor)) + 1e-12
        for j in range(r):
            def score(y):
                start = p+4+2*j*width
                return (2*y[0]-1) * sum(2*x-1 for x in y[start:start+width])

            d = j+3+bits[j]*(r+p)
            assert sum(v * score(y) for y, v in law.items()) == (2*theta)**h * theta**d
            assert sum(v * score(y)**2 for y, v in law.items()) == width * (
                1 + theta**2 * sum(rate**i for i in range(h)))


def check_split_count(n):
    labels = frozenset(range(n))
    sides = [frozenset((0, *xs)) for k in range(1, n-2)
             for xs in combinations(range(1, n), k)]
    reports = list(combinations(sides, n-3))
    valid = [frozenset(t) for t in reports if all(
        a <= b or b <= a or a | b == labels for a, b in combinations(t, 2))]

    def odd(m):
        return prod(2*j+1 for j in range(m+1))

    assert len(valid) == odd(n-3)
    for report in reports:
        matches = Counter(len(s.intersection(report)) for s in valid)
        for b in range(n-2):
            assert sum(v for k, v in matches.items() if k >= b) <= comb(n-3, b)*odd(n-3-b)


def check_remainder():
    def div(v):
        return sum(u*log(u)/2 for u in (1+v, 1-v) if u)

    for t in (0.1, 0.5, 2**(-0.5), 0.75, 0.99):
        for i in range(-100, 101):
            v = i/100
            d = div(v)
            assert div(t*v) <= t**2 * (d - (1-t**2)/12*d**2) + 1e-14


if __name__ == '__main__':
    for p in (0, 1, 3, 9):
        for r in range(1, 5):
            for h in range(4):
                check_split_family(p, r, h)
    for n in range(4, 7):
        check_split_count(n)
    print('Graph traversal, central splits and compatible split counts passed.')
    check_remainder()
    for theta in map(Fraction, ('1/4', '1/2', '2/3', '4/5')):
        for h in range(4):
            check_statistical_formula(h, theta)
        channel = [[(1+theta)/2, (1-theta)/2], [(1-theta)/2, (1+theta)/2]]
        for p, r, h in ((0, 1, 0), (1, 1, 1), (0, 2, 0)):
            check_marginal(p, r, h, [Fraction(1, 2)]*2, channel, theta)
    check_marginal(0, 1, 1, [Fraction(2, 3), Fraction(1, 3)],
                   [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 2)]*2])
    check_marginal(0, 1, 0, [Fraction(1, 3)]*3,
                   [[Fraction(1, 2), Fraction(1, 2), 0],
                    [0, Fraction(1, 2), Fraction(1, 2)],
                    [Fraction(1, 2), 0, Fraction(1, 2)]])
    print('Latent products, recursive marginals, moments and information bounds passed.')
    for rho in map(Fraction, ('1/100', '1/4', '2/3', '1')):
        for n in (120, 1000, 10000, 1234567):
            check_rounding(rho, n)
    print('Rounding and report packing passed.')
