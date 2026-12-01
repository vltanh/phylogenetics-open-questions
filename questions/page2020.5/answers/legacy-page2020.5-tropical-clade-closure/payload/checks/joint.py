#!/usr/bin/env python3
"""Exact joint clade/topology queries with explicit policy/cycle certificates.

The exhaustive policy engine is intended for small instances. It is not a new
polynomial-time mean-payoff solver. All arithmetic and certificates are rational.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import argparse
import json
import math


def rational(value):
    return F(str(value))


def simple_cycles(vertices):
    vertices = tuple(sorted(vertices))
    for length in range(1, len(vertices) + 1):
        for cycle in permutations(vertices, length):
            if cycle[0] == min(cycle):
                yield cycle


def row_values(A, B, x):
    return [max(b + z for b, z in zip(br, x)) - max(a + z for a, z in zip(ar, x))
            for ar, br in zip(A, B)]


def simplify(A, B, strict):
    kept, removed, seen = [], [], {}
    for r, (a, b, flag) in enumerate(zip(A, B, strict)):
        if not flag and all(x <= y for x, y in zip(a, b)):
            removed.append({'row': r, 'reason': 'coordinatewise weak tautology'})
            continue
        key = (tuple(a), tuple(b), flag)
        if key in seen:
            removed.append({'row': r, 'reason': 'duplicate', 'same_as': seen[key]})
            continue
        seen[key] = r
        kept.append(r)
    return ([A[r] for r in kept], [B[r] for r in kept], [strict[r] for r in kept],
            {'kept_rows': kept, 'removed_rows': removed})


def policy_cap(A, B, strict, policy):
    """A zero-slope positive cycle rejects a policy at every margin."""
    incoming = {}
    for row, target in enumerate(policy):
        incoming.setdefault(target, []).append(row)
    best, critical = None, None
    for vertices in simple_cycles(incoming):
        targets = vertices[1:] + vertices[:1]
        for rows in product(*(incoming[target] for target in targets)):
            weight = sum(A[row][source] - B[row][target]
                         for row, source, target in zip(rows, vertices, targets))
            slope = sum(strict[row] for row in rows)
            certificate = {'vertices': list(vertices), 'rows': list(rows),
                           'weight': str(weight), 'strict_edges': slope}
            if slope == 0:
                if weight > 0:
                    return False, None, certificate
            else:
                cap = -weight / slope
                if best is None or cap < best:
                    best, critical = cap, certificate
    return True, best, critical


def policy_witness(A, B, strict, policy, margin):
    m = len(A[0])
    x = [F(0)] * m
    edges = [(k, target, A[r][k] - B[r][target] + margin * strict[r])
             for r, target in enumerate(policy) for k in range(m)]
    for _ in range(m - 1):
        previous = x[:]
        for source, target, weight in edges:
            x[target] = max(x[target], previous[source] + weight)
    assert all(x[target] >= x[source] + weight for source, target, weight in edges)
    assert all(gap >= margin * flag for gap, flag in zip(row_values(A, B, x), strict))
    shift = max(x)
    return [z - shift for z in x]


def solve(A, B, strict=None, max_policies=250000):
    if not A or not A[0] or len(A) != len(B):
        raise ValueError('Require nonempty matrices with the same row count.')
    A = [[rational(x) for x in row] for row in A]
    B = [[rational(x) for x in row] for row in B]
    m = len(A[0])
    if any(len(row) != m for row in A + B):
        raise ValueError('Matrices must have equal positive width.')
    flags = [True] * len(A) if strict is None else list(strict)
    if len(flags) != len(A) or any(type(x) is not bool for x in flags):
        raise ValueError('Supply one Boolean strictness flag per row.')
    original_A, original_B, original_flags = A, B, flags
    A, B, flags, reduction = simplify(A, B, flags)
    if not A:
        return {'feasible': True, 'optimal_margin': 'unbounded', 'coefficients': ['0'] * m,
                'policy': [], 'policy_upper_bounds': [], 'reduction': reduction,
                'policies_checked': 0, 'status': 'exact'}
    count = m ** len(A)
    if count > max_policies:
        raise ValueError(f'{count} policies exceed --max-policies={max_policies}; '
                         'no feasibility conclusion was computed. Export the matrices to a '
                         'general max-plus/mean-payoff solver, or increase the explicit limit.')
    upper_bounds, chosen = [], None
    best = None
    unbounded = False
    for policy in product(range(m), repeat=len(A)):
        possible, cap, cycle = policy_cap(A, B, flags, policy)
        upper_bounds.append({'policy': list(policy), 'possible_at_some_margin': possible,
                             'cap': None if cap is None else str(cap), 'cycle': cycle})
        if possible and (cap is None or chosen is None or (not unbounded and cap > best)):
            chosen, best, unbounded = policy, cap, cap is None
    feasible = chosen is not None and (unbounded or best > 0)
    result = {'feasible': feasible,
              'optimal_margin': ('infeasible even without strict margins' if chosen is None
                                 else 'unbounded' if unbounded else str(best)),
              'policy': None if chosen is None else list(chosen),
              'policy_upper_bounds': upper_bounds, 'reduction': reduction,
              'policies_checked': count, 'status': 'exact'}
    if chosen is not None:
        delta = F(1) if unbounded else best
        x = policy_witness(A, B, flags, chosen, delta)
        gaps = row_values(original_A, original_B, x)
        assert all(g >= delta * flag for g, flag in zip(gaps, original_flags))
        result['coefficients'] = [str(z) for z in x]
        result['row_margins'] = [str(z) for z in gaps]
    return result


def verify_certificate(A, B, strict, result):
    """Check the supplied cycles and potentials without rerunning policy optimization."""
    A = [[rational(x) for x in row] for row in A]
    B = [[rational(x) for x in row] for row in B]
    m = len(A[0])
    original_A, original_B, original_flags = A, B, list(strict)
    A, B, strict, reduction = simplify(A, B, list(strict))
    assert result['reduction'] == reduction
    if not A:
        assert result['feasible'] and result['optimal_margin'] == 'unbounded'
        return True
    records = result['policy_upper_bounds']
    assert len(records) == m ** len(A)
    policies = {tuple(record['policy']) for record in records}
    assert policies == set(product(range(m), repeat=len(A)))
    best = result['optimal_margin']
    if best == 'unbounded':
        # A strict row always gives a positive-slope self-loop in every policy.
        # A finite witness at one chosen margin cannot certify unboundedness.
        assert not any(strict)
    if best != 'unbounded':
        for record in records:
            cycle = record['cycle']
            assert cycle is not None
            vertices, rows = cycle['vertices'], cycle['rows']
            assert vertices and len(set(vertices)) == len(vertices) == len(rows)
            targets = vertices[1:] + vertices[:1]
            assert all(0 <= v < m for v in vertices)
            assert all(0 <= r < len(A) for r in rows)
            assert all(record['policy'][r] == v for r, v in zip(rows, targets))
            weight = sum(A[r][u] - B[r][v] for r, u, v in zip(rows, vertices, targets))
            slope = sum(strict[r] for r in rows)
            assert rational(cycle['weight']) == weight and cycle['strict_edges'] == slope
            if not record['possible_at_some_margin']:
                assert slope == 0 and weight > 0
            else:
                assert slope > 0 and rational(record['cap']) == -weight / slope
                assert best != 'infeasible even without strict margins'
                assert -weight / slope <= rational(best)
    if 'coefficients' in result:
        x = [rational(v) for v in result['coefficients']]
        gaps = row_values(original_A, original_B, x)
        margin = F(1) if best == 'unbounded' else rational(best)
        assert all(g >= margin * flag for g, flag in zip(gaps, original_flags))
        assert result['feasible'] == (best == 'unbounded' or margin > 0)
    else:
        assert not result['feasible'] and best == 'infeasible even without strict margins'
    return True


def validate_trees(trees):
    trees = [[[rational(x) for x in row] for row in tree] for tree in trees]
    if not trees or not trees[0]:
        raise ValueError('Need at least one tree and one taxon.')
    n = len(trees[0])
    for tree in trees:
        if len(tree) != n or any(len(row) != n for row in tree):
            raise ValueError('Tree matrices must be square and have equal size.')
        for a, b in combinations(range(n), 2):
            if tree[a][b] != tree[b][a]:
                raise ValueError('Input tree is not symmetric.')
        for a, b, c in permutations(range(n), 3):
            if tree[a][b] > max(tree[a][c], tree[b][c]):
                raise ValueError('Input tree is not ultrametric.')
    return trees


def query_matrices(trees, clades, exact_topology=False):
    trees = validate_trees(trees)
    n, m = len(trees[0]), len(trees)
    taxa = frozenset(range(n))
    family = {frozenset(C) for C in clades}
    if any(not C <= taxa for C in family):
        raise ValueError('Unknown taxon in the target.')
    family = {C for C in family if 1 < len(C) < n}
    if any(C & D and not (C <= D or D <= C) for C, D in combinations(family, 2)):
        raise ValueError('Target clades are incompatible; no tree can realize them jointly.')
    A, B, strict, labels = [], [], [], []
    if exact_topology:
        hierarchy = family | {taxa} | {frozenset({i}) for i in taxa}
        buckets = {}
        for pair in combinations(range(n), 2):
            parent = min((C for C in hierarchy if set(pair) <= C), key=len)
            buckets.setdefault(parent, []).append(pair)
        representatives = {C: pairs[0] for C, pairs in buckets.items()}
        for C in sorted(buckets, key=lambda C: (len(C), sorted(C))):
            ref = representatives[C]
            for pair in buckets[C][1:]:
                for left, right in ((pair, ref), (ref, pair)):
                    A.append([tree[left[0]][left[1]] for tree in trees])
                    B.append([tree[right[0]][right[1]] for tree in trees])
                    strict.append(False)
                    labels.append({'equality': [list(left), list(right)]})
            if C != taxa:
                parent = min((D for D in buckets if C < D), key=len)
                right = representatives[parent]
                A.append([tree[ref[0]][ref[1]] for tree in trees])
                B.append([tree[right[0]][right[1]] for tree in trees])
                strict.append(True)
                labels.append({'edge': [sorted(C), sorted(parent)]})
    else:
        for C in sorted(family, key=lambda C: (len(C), sorted(C))):
            heights = [max(tree[a][b] for a, b in combinations(sorted(C), 2)) for tree in trees]
            for a in sorted(C):
                for b in sorted(taxa - C):
                    A.append(heights[:])
                    B.append([tree[a][b] for tree in trees])
                    strict.append(True)
                    labels.append({'clade': sorted(C), 'crossing_pair': [a, b]})
    if not A:
        A, B, strict, labels = [[F(0)] * m], [[F(0)] * m], [False], [{'trivial': True}]
    return trees, A, B, strict, labels


def tropical(trees, coefficients):
    n = len(trees[0])
    return [[F(0) if a == b else max(x + tree[a][b] for x, tree in zip(coefficients, trees))
             for b in range(n)] for a in range(n)]


def encode_matrices(A, B, perturb_weak_integer=False):
    A = [[rational(x) for x in row] for row in A]
    B = [[rational(x) for x in row] for row in B]
    q, m = len(A), len(A[0])
    W = max(abs(x) for row in A + B for x in row)
    epsilon = F(1, m + q + 1) if perturb_weak_integer else F(0)
    if perturb_weak_integer and any(x.denominator != 1 for row in A + B for x in row):
        raise ValueError('The strictness bridge expects integer source matrices.')
    shifted_A = [[x - epsilon + W + 1 for x in row] for row in A]
    shifted_B = [[x + W + 1 for x in row] for row in B]
    H = 2 * W + 3
    trees = []
    for j in range(m):
        tree = [[F(0)] * (3 * q) for _ in range(3 * q)]
        for x, y in combinations(range(3 * q), 2):
            r, a = divmod(x, 3)
            s, b = divmod(y, 3)
            if r != s:
                value = H + max(r, s)
            else:
                value = (shifted_A[r][j] if (a, b) == (0, 1) else
                         shifted_B[r][j] if (a, b) == (0, 2) else
                         max(shifted_A[r][j], shifted_B[r][j]))
            tree[x][y] = tree[y][x] = value
        trees.append(tree)
    return trees, [[3 * r, 3 * r + 1] for r in range(q)], epsilon


def sparse_padding(A, B):
    m = len(A[0])
    rows = []
    for a, b in zip(A, B):
        if not any(x is not None for x in a):
            continue
        if not any(x is not None for x in b):
            return [[F(1)] * m], [[F(0)] * m], {'trivial_infeasibility': True}
        rows.append((a, b))
    if not rows:
        return [[F(0)] * m], [[F(0)] * m], {'tautology': True}
    W = max(abs(int(x)) for a, b in rows for x in a + b if x is not None)
    if any(F(x).denominator != 1 for a, b in rows for x in a + b if x is not None):
        raise ValueError('Sparse finiteization expects integer coefficients.')
    K = (m + len(rows)) * W
    M = K + W + 1
    left = [[F(-M if x is None else x) for x in a] for a, _ in rows]
    right = [[F(-M if x is None else x) for x in b] for _, b in rows]
    for k in range(m):
        for l in range(m):
            left.append([F(0 if j == k else -M) for j in range(m)])
            right.append([F(K if j == l else -M) for j in range(m)])
    return left, right, {'W': W, 'K': K, 'M': M, 'retained_rows': len(rows), 'bound_rows': m * m}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('--max-policies', type=int, default=250000)
    parser.add_argument('--output')
    args = parser.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    if 'trees' in data:
        trees, A, B, strict, labels = query_matrices(data['trees'], data.get('clades', []),
                                                  data.get('exact_topology', False))
    else:
        A, B = data['A'], data['B']
        strict = data.get('strict', [True] * len(A))
        trees, labels = None, None
    result = solve(A, B, strict, args.max_policies)
    verify_certificate(A, B, strict, result)
    result['certificate_verified'] = True
    result['matrix_A'] = [[str(x) for x in row] for row in A]
    result['matrix_B'] = [[str(x) for x in row] for row in B]
    result['strict_rows'] = strict
    if labels is not None:
        result['row_labels'] = labels
    if trees is not None and 'coefficients' in result:
        witness = tropical(trees, [rational(x) for x in result['coefficients']])
        result['witness'] = [[str(x) for x in row] for row in witness]
    rendered = json.dumps(result, indent=2) + '\n'
    if args.output:
        with open(args.output, 'w') as handle:
            handle.write(rendered)
    else:
        print(rendered, end='')


if __name__ == '__main__':
    main()
