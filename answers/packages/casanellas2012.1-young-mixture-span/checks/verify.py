#!/usr/bin/env python3
"""Exact rational checks of actual hidden-state sums. Does not run Lean."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parents[1]

def colors_of(sizes):
    return tuple(c for c, size in enumerate(sizes) for _ in range(size))

def key(word, colors):
    first = {}
    return (tuple(colors[b] for b in word), tuple(first.setdefault(b, len(first)) for b in word))

def below(p, q):
    return p[0] == q[0] and all(p[1][i] != p[1][j] or q[1][i] == q[1][j]
                               for i in range(len(p[1])) for j in range(len(p[1])))

def group_permutations(colors):
    blocks = [[i for i, d in enumerate(colors) if d == c] for c in sorted(set(colors))]
    for images in product(*(permutations(block) for block in blocks)):
        perm = list(range(len(colors)))
        for block, image in zip(blocks, images):
            for b, dest in zip(block, image):
                perm[b] = dest
        yield tuple(perm)

def make_tree(word, colors):
    """Vertex/edge graph; singleton hubs and unary roots are suppressed."""
    n, k = len(word), len(colors)
    groups = defaultdict(list)
    for i, b in enumerate(word):
        groups[b].append(i)
    edges, nv, clones = [], n, []
    identity = tuple(tuple(Q(a == b) for b in range(k)) for a in range(k))
    for b, leaves in groups.items():
        if len(leaves) == 1:
            hub = leaves[0]
        else:
            hub, nv = nv, nv + 1
            edges.extend((hub, leaf, identity) for leaf in leaves)
        clones.append((b, hub))
    def on_color(b):
        size = colors.count(colors[b])
        return tuple(Q(colors[s] == colors[b], size) for s in range(k))
    if len(clones) == 1:
        b, root = clones[0]
        pi = on_color(b)
    else:
        root, nv = nv, nv + 1
        pi = tuple(Q(1, k) for _ in range(k))
        for b, hub in clones:
            edges.append((root, hub, tuple(on_color(b) for _ in range(k))))
    children = defaultdict(list)
    for a, b, _ in edges:
        children[a].append(b)
    assert all(len(v) >= 2 for v in children.values())
    assert set(range(n)) == set(range(nv)) - set(children)
    assert len(edges) == nv - 1 and len(edges) + 2 <= 2 * n
    assert sum(pi) == 1 and all(sum(row) == 1 for _, _, m in edges for row in m)
    return n, k, nv, root, pi, edges

def smooth(tree, eps):
    n, k, nv, root, pi, edges = tree
    blend = lambda a: (1 - eps) * a + eps / k
    return n, k, nv, root, tuple(map(blend, pi)), [
        (a, b, tuple(tuple(map(blend, row)) for row in m)) for a, b, m in edges]

def hidden_state_sum(tree):
    """Original Markov formula; independent of the flag/product formula."""
    n, k, nv, root, pi, edges = tree
    out = {word: Q(0) for word in product(range(k), repeat=n)}
    for state in product(range(k), repeat=nv):
        value = pi[state[root]]
        for a, b, matrix in edges:
            value *= matrix[state[a]][state[b]]
            if not value:
                break
        if value:
            out[state[:n]] += value
    return out

def exact_rank(rows):
    matrix = [list(map(Q, row)) for row in rows]
    row = 0
    for col in range(len(matrix[0])):
        pivot = next((j for j in range(row, len(matrix)) if matrix[j][col]), None)
        if pivot is None:
            continue
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        scale = matrix[row][col]
        matrix[row] = [x / scale for x in matrix[row]]
        for j in range(row + 1, len(matrix)):
            scale = matrix[j][col]
            if scale:
                matrix[j] = [a - scale * b for a, b in zip(matrix[j], matrix[row])]
        row += 1
        if row == len(matrix):
            break
    return row

def lagrange_zero(nodes):
    ans = []
    for i, x in enumerate(nodes):
        weight = Q(1)
        for j, y in enumerate(nodes):
            if i != j:
                weight *= -y / (x - y)
        ans.append(weight)
    return ans

def verify_case(sizes, n, counters):
    colors = colors_of(sizes)
    k = len(colors)
    words = list(product(range(k), repeat=n))
    reps = {}
    for word in words:
        reps.setdefault(key(word, colors), word)
    patterns = sorted(reps, key=lambda p: (len(set(p[1])), p))
    perms = list(group_permutations(colors))
    orbits = {min(tuple(g[b] for b in word) for g in perms) for word in words}
    assert len(orbits) == len(patterns)
    for word in words:
        orbit = {tuple(g[b] for b in word) for g in perms}
        assert orbit == {x for x in words if key(x, colors) == key(word, colors)}
    counters['orbit_words'] += len(words)
    inverse, model_vectors = {}, {}
    for p in patterns:
        coeff = defaultdict(int, {p: 1})
        for q in patterns:
            if p != q and below(p, q):
                for r, c in inverse[q].items():
                    coeff[r] -= c
        inverse[p] = {r: c for r, c in coeff.items() if c}
        for word in words:
            assert sum(c * below(r, key(word, colors)) for r, c in inverse[p].items()) == (key(word, colors) == p)
            counters['inversion_coordinates'] += 1
        tree = make_tree(reps[p], colors)
        observed = hidden_state_sum(tree)
        scale = Q(1)
        for b in set(reps[p]):
            scale /= colors.count(colors[b])
        for word in words:
            assert observed[word] == scale * below(p, key(word, colors))
            counters['tree_coordinates'] += 1
        assert sum(observed.values()) == 1
        model_vectors[p] = observed
        counters['boundary_models'] += 1
        if n <= 3:
            size = len(tree[-1]) + 2
            nodes = [Q(i, size + 1) for i in range(1, size + 1)]
            weights = lagrange_zero(nodes)
            assert sum(weights) == 1
            observed_positive = []
            for eps in nodes:
                candidate = smooth(tree, eps)
                assert all(a > 0 for a in candidate[4]) and sum(candidate[4]) == 1
                assert all(a > 0 for _, _, m in candidate[5] for r in m for a in r)
                assert all(sum(r) == 1 for _, _, m in candidate[5] for r in m)
                for g in perms:
                    assert all(candidate[4][g[a]] == candidate[4][a] for a in range(k))
                    assert all(m[g[a]][g[b]] == m[a][b] for _, _, m in candidate[5]
                               for a in range(k) for b in range(k))
                values = hidden_state_sum(candidate)
                assert sum(values.values()) == 1 and all(a > 0 for a in values.values())
                observed_positive.append(values)
                counters['positive_models'] += 1
            for word in words:
                assert sum(weight * vals[word] for weight, vals in zip(weights, observed_positive)) == observed[word]
                counters['interpolation_coordinates'] += 1
    rank = exact_rank([[model_vectors[p][reps[q]] for p in patterns] for q in patterns])
    assert rank == len(patterns)
    return {'block_sizes': sizes, 'leaves': n, 'patterns': len(patterns),
            'group_orbits': len(orbits), 'actual_model_rank': rank,
            'positive_interpolation_checked': n <= 3}

def main():
    counters = defaultdict(int)
    cases = [verify_case(sizes, n, counters)
             for sizes in [(3, 1), (2, 2), (2, 1), (1, 1), (3,), (1, 1, 1)]
             for n in range(1, 5)]
    result = {'status': 'passed', 'arithmetic': 'exact rational',
              'lean_compilation': 'not run', 'cases': cases, 'counts': dict(counters)}
    (ROOT / 'checks/results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'cases': len(cases), **counters}, sort_keys=True))
if __name__ == '__main__':
    main()
