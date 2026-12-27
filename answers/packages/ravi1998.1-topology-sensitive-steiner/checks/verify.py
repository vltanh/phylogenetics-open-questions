#!/usr/bin/env python3
"""Exact finite-metric checks of literal candidate medians, trees, and sampling.

No third-party packages. All probabilities and coefficients use Fraction.
"""
from __future__ import annotations
from certify import certify
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import argparse
import json
from pathlib import Path

@dataclass(frozen=True)
class Leaf:
    id: int

@dataclass(frozen=True)
class Node:
    reference: int
    children: tuple


def leaves(t):
    return (t.id,) if isinstance(t, Leaf) else sum((leaves(c) for c in t.children), ())


def refroot(t, labels):
    return labels[t.id] if isinstance(t, Leaf) else t.reference


def refcost(t, labels, D):
    if isinstance(t, Leaf):
        return 0
    return sum(refcost(c, labels, D) + D[t.reference][refroot(c, labels)] for c in t.children)


def rootlabel(t, A, labels):
    return labels[t.id] if isinstance(t, Leaf) else A[0]


def cost(t, A, labels, D):
    if isinstance(t, Leaf):
        return 0
    x, kids = A
    return sum(cost(c, B, labels, D) + D[x][rootlabel(c, B, labels)]
               for c, B in zip(t.children, kids))


def internal_labels(t, A):
    if isinstance(t, Leaf):
        return set()
    return {A[0]} | set().union(*(internal_labels(c, B) for c, B in zip(t.children, A[1])))


def candidates(ids, p, labels, D, salt=0):
    """Exactly one tied median per indexed leaf subset. For q < 3 choose a leaf."""
    M = {}
    for q in range(1, min(p, len(ids)) + 1):
        for S in combinations(sorted(ids), q):
            pool = sorted({labels[i] for i in S}) if q < 3 else range(len(D))
            vals = [(sum(D[x][labels[i]] for i in S), x) for x in pool]
            v = min(a for a, _ in vals)
            tied = [x for a, x in vals if a == v]
            M[frozenset(S)] = tied[(salt + sum((j + 1) * i for j, i in enumerate(S))) % len(tied)]
            # Even q<3 is a true median over the entire finite metric space.
            assert sum(D[M[frozenset(S)]][labels[i]] for i in S) == min(
                sum(D[x][labels[i]] for i in S) for x in range(len(D)))
    return M, set(labels.values()) | set(M.values())


def sample(t, M):
    """Full literal product experiment, retaining each actual tree labeling."""
    if isinstance(t, Leaf):
        return [(F(1), t.id, None)]
    out = []
    for zs in product(*(sample(c, M) for c in t.children)):
        weight = F(1)
        for w, _, _ in zs:
            weight *= w
        reps = [z[1] for z in zs]
        assert len(set(reps)) == len(reps), "Subsets cannot reuse leaf occurrences"
        m = M[frozenset(reps)]
        A = (m, tuple(z[2] for z in zs))
        for r in reps:
            out.append((weight / len(reps), r, A))
    assert sum(w for w, _, _ in out) == 1
    return out


def bound(t, labels, D, a=F(0), b=F(0)):
    if isinstance(t, Leaf):
        return F(0)
    q = 1 + (a + b) / len(t.children)
    return sum((q * D[t.reference][refroot(c, labels)] + bound(c, labels, D, F(1), q)
                for c in t.children), F(0))


def coefficients(t, a=F(0), b=F(0), depth=0):
    if isinstance(t, Leaf):
        return []
    q = 1 + (a + b) / len(t.children)
    return [(q, depth, len(t.children))] + sum(
        (coefficients(c, F(1), q, depth + 1) for c in t.children), [])


def exact_dp(t, allowed, labels, D):
    """Sankoff recurrence with reconstruction, independent of random sampler."""
    if isinstance(t, Leaf):
        return {labels[t.id]: (0, None)}
    child_tables = [exact_dp(c, allowed, labels, D) for c in t.children]
    out = {}
    for x in sorted(allowed):
        value, labs = 0, []
        for table in child_tables:
            y = min(table, key=lambda y: (table[y][0] + D[x][y], y))
            value += table[y][0] + D[x][y]
            labs.append(table[y][1])
        out[x] = (value, (x, tuple(labs)))
    return out


def solve(t, allowed, labels, D):
    tab = exact_dp(t, allowed, labels, D)
    x = min(tab, key=lambda y: (tab[y][0], y))
    return tab[x]


def relabel_reference(t, A):
    return t if isinstance(t, Leaf) else Node(A[0], tuple(
        relabel_reference(c, B) for c, B in zip(t.children, A[1])))


def metric(rng, n):
    D = [[0 if i == j else rng.randint(1, 8) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            D[i][j] = D[j][i]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                D[i][j] = min(D[i][j], D[i][k] + D[k][j])
    return D


def random_tree(rng, k, npoints, p):
    todo = [Leaf(i) for i in range(k)]
    while len(todo) > 1:
        d = rng.randint(2, min(p, len(todo)))
        chosen = sorted(rng.sample(range(len(todo)), d), reverse=True)
        kids = tuple(todo.pop(i) for i in chosen)
        todo.append(Node(rng.randrange(npoints), kids))
    return todo[0]


def rooted_checks(t, labels, D, p, salt, counts):
    ids = leaves(t)
    assert len(ids) == len(set(ids))
    M, C = candidates(ids, p, labels, D, salt)
    law = sample(t, M)
    for w, r, A in law:
        assert w > 0 and r in ids
        assert internal_labels(t, A) <= C
        counts['sampled_labelings'] += 1
    for a, b in [(F(0), F(0)), (F(1), F(0)), (F(1), F(3, 2)), (F(0), F(2))]:
        E = sum(w * (cost(t, A, labels, D) +
                    a * D[rootlabel(t, A, labels)][labels[r]] +
                    b * D[refroot(t, labels)][labels[r]]) for w, r, A in law)
        assert E <= bound(t, labels, D, a, b), (E, bound(t, labels, D, a, b), t)
        counts['boundary_potential_cases'] += 1
    alg, A = solve(t, C, labels, D)
    opt, O = solve(t, range(len(D)), labels, D)
    topt = relabel_reference(t, O)
    R = max(q for q, _, _ in coefficients(t))
    assert alg <= min(cost(t, Z, labels, D) for _, _, Z in law)
    assert alg <= bound(t, labels, D)
    assert alg <= bound(topt, labels, D) <= R * opt
    assert refcost(topt, labels, D) == opt
    counts['exact_candidate_dp_cases'] += 1
    # The reference labeling need not be optimal.
    assert bound(t, labels, D) <= R * refcost(t, labels, D)
    nonroot = [entry for entry in coefficients(t) if entry[1] > 0]
    if nonroot:
        d = min(q[2] for q in nonroot)
        h = max(q[1] for q in nonroot)
        envelope = F(d + 1, d - 1) - F(2, (d - 1) * d ** h)
        assert R <= envelope
        counts['finite_depth_cases'] += 1
    return alg, opt, R


def as_graph(t, labels):
    """Suppress a degree-two original root before trying other root positions."""
    adj, refs = {}, {}
    nxt = max(labels) + 1
    def rec(u):
        nonlocal nxt
        if isinstance(u, Leaf):
            adj.setdefault(u.id, set())
            refs[u.id] = labels[u.id]
            return u.id
        v = nxt
        nxt += 1
        adj[v] = set()
        refs[v] = u.reference
        for c in u.children:
            w = rec(c)
            adj[v].add(w)
            adj[w].add(v)
        return v
    root = rec(t)
    if len(adj[root]) == 2:
        a, b = adj.pop(root)
        adj[a].remove(root)
        adj[b].remove(root)
        adj[a].add(b)
        adj[b].add(a)
        refs.pop(root)
    return adj, refs


def rootings(adj, refs, labels):
    def branch(v, parent):
        if v in labels:
            return Leaf(v)
        return Node(refs[v], tuple(branch(w, v) for w in sorted(adj[v]) if w != parent))
    for a in sorted(adj):
        for b in sorted(adj[a]):
            if a < b:
                # Set the artificial reference root to an endpoint, preserving cost exactly.
                yield ('edge', a, b), Node(refs[a], (branch(a, b), branch(b, a)))
    for v in sorted(adj):
        if v not in labels:
            yield ('vertex', v), branch(v, None)


def adaptive(t, labels, D, M, C, p, a=F(0), b=F(0)):
    """Return a witness, weighted bound and factor using exact rational arithmetic."""
    if isinstance(t, Leaf):
        return t.id, None, F(0), F(1)
    d = len(t.children)
    med = 1 + (a + b) / d if d <= p else None
    leaf = 2 - (2 - b) / d
    q = min(leaf, med) if med is not None else leaf
    children = [adaptive(c, labels, D, M, C, p, F(1), q) for c in t.children]
    reps = [r for r, _, _, _ in children]
    assert len(set(reps)) == d
    O = t.reference
    if q == med:
        y = M[frozenset(reps)]
        r = min(reps, key=lambda i: a * D[y][labels[i]] + b * D[O][labels[i]])
    else:
        r = min(reps, key=lambda i: D[O][labels[i]])
        y = labels[r]
    A = (y, tuple(data[1] for data in children))
    total = sum(q * D[O][refroot(c, labels)] + v[2] for c, v in zip(t.children, children))
    R = max([q] + [v[3] for v in children])
    assert r in leaves(t) and internal_labels(t, A) <= C
    assert cost(t, A, labels, D) + a * D[y][labels[r]] + b * D[O][labels[r]] <= total
    assert total <= R * refcost(t, labels, D)
    if b < 2:
        assert R < 2
    return r, A, total, R


def test_topology(t, labels, D, p, salt):
    M, C = candidates(leaves(t), p, labels, D, salt)
    alg, _ = solve(t, C, labels, D)
    opt, _ = solve(t, range(len(D)), labels, D)
    adj, refs = as_graph(t, labels)
    edges = [[str(i), str(j)] for i in adj for j in adj[i] if i < j]
    cert = certify({'edges': edges, 'p': p})
    factors = {}
    for pos, rt in rootings(adj, refs, labels):
        assert solve(rt, C, labels, D)[0] == alg
        o, O = solve(rt, range(len(D)), labels, D)
        assert o == opt
        _, A, upper, R = adaptive(rt, labels, D, M, C, p)
        assert alg <= cost(rt, A, labels, D) <= upper
        topt = relabel_reference(rt, O)
        _, B, right, cap = adaptive(topt, labels, D, M, C, p)
        assert R == cap and alg <= cost(rt, B, labels, D) <= right <= R * opt
        adaptive(rt, labels, D, M, C, p, F(5, 3), F(7, 4))
        key = (pos[0], *sorted(map(str, pos[1:])))
        factors[key] = R
    assert len(factors) == cert['root_positions_examined']
    assert min(factors.values()) == F(cert['topology_bound']) == factors[tuple(cert['selected_root'])]
    assert alg <= F(cert['combined_bound']) * opt
    return cert['topology_bound']


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rng = Random(19980129)
    counts = dict(sampled_labelings=0, boundary_potential_cases=0, exact_candidate_dp_cases=0,
                  finite_depth_cases=0, root_position_cases=0, candidate_subsets=0)
    for case in range(72):
        p = 2 + case % 3
        k = rng.randint(3, 8)
        npoints = rng.randint(3, 6)
        D = metric(rng, npoints)
        labels = {i: rng.randrange(npoints) for i in range(k)}
        t = random_tree(rng, k, npoints, p)
        for salt in range(3):
            rooted_checks(t, labels, D, p, salt, counts)
            counts['candidate_subsets'] += sum(len(list(combinations(range(k), q)))
                                               for q in range(1, min(p, k) + 1))
        if case % 3 == 0:
            M, C = candidates(leaves(t), p, labels, D)
            adj, refs = as_graph(t, labels)
            graph_reference = sum(D[refs[a]][refs[b]] for a in adj for b in adj[a] if a < b)
            assert graph_reference <= refcost(t, labels, D)
            target = None
            for pos, rooted in rootings(adj, refs, labels):
                if pos[0] == "vertex" and len(rooted.children) > p:
                    continue
                a, _ = solve(rooted, C, labels, D)
                o, _ = solve(rooted, range(npoints), labels, D)
                if target is None:
                    target = a, o
                assert (a, o) == target, "Candidate algorithm must be independent of root"
                # Subdivision preserves reference cost and both exact DP objectives.
                assert refcost(rooted, labels, D) == graph_reference
                R = max(q for q, _, _ in coefficients(rooted))
                assert a <= R * o
                counts['root_position_cases'] += 1
    # A transparent genuinely irregular example: internal degrees 4,5,4.
    labels = {i: i % 3 for i in range(9)}
    left = Node(0, tuple(Leaf(i) for i in range(3)))
    right = Node(1, tuple(Leaf(i) for i in range(3, 6)))
    t = Node(2, (left, right, Leaf(6), Leaf(7), Leaf(8)))
    adj, refs = as_graph(t, labels)
    examples = {}
    for p in (4, 5):
        vals = [(max(q for q, _, _ in coefficients(rt)), loc)
                for loc, rt in rootings(adj, refs, labels) if len(rt.children) <= p]
        value, loc = min(vals)
        examples[f'irregular_degrees_4_5_4_budget_{p}'] = {
            'best_certificate': str(value), 'root': list(loc)}
    assert examples['irregular_degrees_4_5_4_budget_4']['best_certificate'] == '11/6'
    assert examples['irregular_degrees_4_5_4_budget_5']['best_certificate'] == '5/3'
    labels2 = {i: i % 3 for i in range(12)}
    t2 = Node(2, (Node(0, tuple(Leaf(i) for i in range(4))),
                  Node(1, tuple(Leaf(i) for i in range(4, 8))),
                  Leaf(8), Leaf(9), Leaf(10), Leaf(11)))
    adj2, refs2 = as_graph(t2, labels2)
    for p in (5, 6):
        vals = [(max(q for q, _, _ in coefficients(rt)), loc)
                for loc, rt in rootings(adj2, refs2, labels2) if len(rt.children) <= p]
        value, loc = min(vals)
        examples[f'irregular_degrees_5_6_5_budget_{p}'] = {
            'best_certificate': str(value), 'root': list(loc), 'known_baseline': '11/6'}
    assert examples['irregular_degrees_5_6_5_budget_5']['best_certificate'] == '8/5'
    assert examples['irregular_degrees_5_6_5_budget_6']['best_certificate'] == '3/2'
    for k in range(3, 10):
        for p in range(2, 5):
            D = metric(rng, 5)
            for salt in range(3):
                labels = {i: rng.randrange(5) if salt else 0 for i in range(k)}
                test_topology(random_tree(rng, k, 5, k), labels, D, p, salt)
                counts['adaptive_trees'] = counts.get('adaptive_trees', 0) + 1
    for d in (4, 5, 7):
        t = Node(0, tuple(Node(j, tuple(Leaf(j*d+i) for i in range(d))) for j in range(3)))
        labels = {i: i % 5 for i in range(3*d)}
        value = test_topology(t, labels, metric(rng, 5), 3, d)
        assert F(value) == 2 - F(1, d) < 2 - F(2, 3*d)
        examples[f'ternary_root_fan_{d}'] = {'adaptive_certificate': value}
    for k in (3, 4, 5, 7):
        edges = [['a', str(i)] for i in range(k)]
        cert = certify({'p': 2, 'edges': edges})
        assert F(cert['topology_bound']) == 2 - F(2, k)
        assert certify({'p': k, 'edges': edges})['topology_bound'] == '1'
    assert certify({'p': 2, 'edges': [['a', 'b']]})['topology_bound'] == '1'
    result = {'status': 'passed', 'seed': 19980129, 'counts': counts,
              'examples': examples,
              'boundary': 'Exact finite-metric tests of the recurrences and optimization.'}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
