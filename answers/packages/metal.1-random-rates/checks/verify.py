#!/usr/bin/env python3
"""Exact rational checks: durations are integers times log(2), rates integers.
The continuous coalescent integrals are rational; no float comparison is used.
"""
from fractions import Fraction as Q
from itertools import product, combinations
import json
import random

def decay(r, t):
    return Q(1, 2 ** (r * t))

def one_edge(c, r, t, parent):
    b = decay(c + 2 * r, t)
    return Q(c, c + 2 * r) * (1 - b) + b * parent

def moments(edge, parent):
    c, t, atoms = edge
    g = sum((p * decay(r, t) for p, r in atoms), Q(0))
    h = sum((p * decay(r, t) ** 2 for p, r in atoms), Q(0))
    child = sum((p * one_edge(c, r, t, parent) for p, r in atoms), Q(0))
    return g, h, child

def shapes(items):
    if len(items) == 1:
        yield items[0]
        return
    first, rest = items[0], items[1:]
    for mask in range(1 << len(rest)):
        a = [first] + [x for i, x in enumerate(rest) if mask & (1 << i)]
        b = [x for i, x in enumerate(rest) if not mask & (1 << i)]
        if b:
            for x in shapes(a):
                for y in shapes(b):
                    yield x, y

def indexed(tree):
    children, parent, leaves = {}, {}, {}
    count = 0
    def visit(t, up=None):
        nonlocal count
        node, count = count, count + 1
        if up is not None:
            parent[node] = up
        if isinstance(t, tuple):
            children[node] = [visit(t[0], node), visit(t[1], node)]
        else:
            leaves[t] = node
        return node
    return visit(tree), children, parent, leaves

def ancestors(v, parent):
    out = [v]
    while v in parent:
        v = parent[v]
        out.append(v)
    return out

def paths(a, b, parent):
    aa, bb = ancestors(a, parent), ancestors(b, parent)
    common = next(v for v in aa if v in bb)
    return aa[:aa.index(common)], bb[:bb.index(common)], aa[aa.index(common):-1], common

def factors(root, children, edges, root_law):
    c, atoms = root_law
    f = {root: sum((p * Q(c, c + 2 * r) for p, r in atoms), Q(0))}
    g, todo = {}, [root]
    while todo:
        up = todo.pop()
        for child in children.get(up, []):
            g[child], _, f[child] = moments(edges[child], f[up])
            todo.append(child)
    return g, f

def pair(a, b, parent, g, f):
    left, right, _, common = paths(a, b, parent)
    ans = f[common]
    for e in left + right:
        ans *= g[e]
    return ans

def direct(a, b, parent, edges, root_law):
    """Average conditional laws over complete relevant environment assignments.
    No pre-averaged edge products are used in this independent computation.
    """
    left, right, above, _ = paths(a, b, parent)
    ids = left + right + above
    laws = [edges[e][2] for e in ids] + [root_law[1]]
    total, count = Q(0), 0
    for atoms in product(*laws):
        probability, rates = Q(1), {}
        for e, (p, r) in zip(ids, atoms[:-1]):
            probability *= p
            rates[e] = r
        p0, r0 = atoms[-1]
        probability *= p0
        c0 = root_law[0]
        value = Q(c0, c0 + 2 * r0)
        for e in reversed(above):
            c, t, _ = edges[e]
            value = one_edge(c, rates[e], t, value)
        for e in left + right:
            value *= decay(rates[e], edges[e][1])
        total += probability * value
        count += 1
    return total, count

def quartet_sums(taxa, parent):
    def distance(a, b):
        x, y, _, _ = paths(a, b, parent)
        return len(x) + len(y)
    a, b, c, d = taxa
    return [distance(a, b) + distance(c, d), distance(a, c) + distance(b, d),
            distance(a, d) + distance(b, c)]

def run():
    rng = random.Random(20261129)
    out = dict(local_cases=0, boundary_cases=0, tree_cases=0, pair_cases=0,
               environment_assignments=0, quartet_cases=0, envelope_cases=0)
    laws = [((Q(1), r),) for r in range(4)]
    laws += [((p, r), (1 - p, s)) for p in (Q(1, 4), Q(1, 2), Q(2, 3))
             for r in range(4) for s in range(r + 1, 4)]
    for atoms, c, t, parent in product(laws, range(1, 4), range(4),
                                     (Q(1, 7), Q(1, 2), Q(5, 6), Q(1))):
        g, h, child = moments((c, t, atoms), parent)
        variance = sum((p * (decay(r, t) - g) ** 2 for p, r in atoms), Q(0))
        gain = sum((p * (one_edge(c, r, t, parent) - decay(r, t) ** 2 * parent)
                    for p, r in atoms), Q(0))
        assert variance == h - g * g
        assert child - g * g * parent == parent * variance + gain
        assert 0 < g <= 1 and 0 < child <= 1
        assert child >= g * g * parent
        assert child >= g * g * (1 - decay(c, t) + decay(c, t) * parent)
        if t:
            expected = parent == 1 and all(r == 0 for _, r in atoms)
            assert (child == g * g * parent) == expected
            assert (child == 1) == expected
            out['boundary_cases'] += 2
        out['local_cases'] += 1
    trees = list(shapes(list(range(4)))) + list(shapes(list(range(5))))
    trees += [((0, 1), ((2, 3), (4, 5))), (((0, 1), (2, 3)), ((4, 5), (6, 7)))]
    for tree in trees:
        root, children, parent, leaves = indexed(tree)
        edges = {e: (rng.randrange(1, 4), rng.randrange(1, 4),
                     ((Q(1, 3), rng.randrange(1, 3)), (Q(2, 3), rng.randrange(3, 5))))
                 for e in parent}
        root_law = 2, ((Q(2, 5), 1), (Q(3, 5), 4))
        g, f = factors(root, children, edges, root_law)
        for a, b in combinations(leaves.values(), 2):
            value = pair(a, b, parent, g, f)
            explicit, cnt = direct(a, b, parent, edges, root_law)
            assert value == explicit
            out['pair_cases'] += 1
            out['environment_assignments'] += cnt
            x, y, _, _ = paths(a, b, parent)
            duration = sum(edges[e][1] for e in x + y)
            assert value >= decay(4, duration) * Q(1, 9)
            out['envelope_cases'] += 1
        for e, up in parent.items():
            assert Q(1, 9) <= f[e] <= Q(3, 5)
            if e in children:
                c, t, atoms = edges[e]
                ratio = f[e] / (g[e] ** 2 * f[up])
                assert ratio >= 1 + Q(2, 3) * (1 - decay(1, t))
                out['envelope_cases'] += 1
        for a, b, c, d in combinations(leaves.values(), 4):
            q = lambda x, y: pair(x, y, parent, g, f)
            products = [q(a, b) * q(c, d), q(a, c) * q(b, d), q(a, d) * q(b, c)]
            sums = quartet_sums((a, b, c, d), parent)
            true = min(range(3), key=sums.__getitem__)
            wrong = [i for i in range(3) if i != true]
            assert products[true] > products[wrong[0]] == products[wrong[1]]
            out['quartet_cases'] += 1
        out['tree_cases'] += 1
    print(json.dumps(out, indent=2, sort_keys=True))
    return out

if __name__ == '__main__':
    run()
