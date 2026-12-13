"""Exact finite checks for split separation and the supplied-family estimator."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, log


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
    assert info <= log(2) * float((2 * theta**2)**h) + 1e-12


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


if __name__ == '__main__':
    cases = 0
    for p in (0, 1, 3, 9):
        for r in range(1, 5):
            for h in range(4):
                check_split_family(p, r, h)
                cases += 2**r
    for h in range(4):
        for theta in map(Fraction, ('1/4', '1/2', '2/3')):
            check_statistical_formula(h, theta)
    for rho in map(Fraction, ('1/100', '1/4', '2/3', '1')):
        for n in (120, 1000, 10000, 1234567):
            check_rounding(rho, n)
    print(f'{cases} labelled trees passed full-graph split checks.')
    print('12 exact CFN moment checks and numerical boundary-information checks passed.')
