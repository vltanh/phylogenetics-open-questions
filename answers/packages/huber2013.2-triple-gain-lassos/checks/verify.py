"""Exact, independent tests of the claims; no Lean invocation."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import random
from gain_lasso import RootedTree, analyze, minimum_weight_basis, validate_certificate


@lru_cache(None)
def binary_trees(xs):
    if len(xs) == 1:
        return (xs[0],)
    output = []
    for size in range(1, len(xs)):
        for rest in combinations(xs[1:], size-1):
            left = (xs[0],)+rest
            right = tuple(x for x in xs if x not in left)
            output.extend((a, b) for a in binary_trees(left) for b in binary_trees(right))
    return tuple(output)


def independent_rows(rows):
    """Exact Gaussian elimination, separate from the gain-graph algorithms."""
    basis, chosen = {}, []
    for i, rr in enumerate(rows):
        row = list(map(Q, rr))
        for pivot in sorted(basis):
            a = row[pivot]
            if a:
                row = [x-a*y for x, y in zip(row, basis[pivot])]
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is not None:
            a = row[pivot]
            basis[pivot] = [x/a for x in row]
            chosen.append(i)
    return chosen


def vector(vertices, row):
    u, v, c = row
    out = [Q(0)]*len(vertices)
    out[vertices.index(u)] += 1
    out[vertices.index(v)] += Q(c)
    return out


def caterpillar(labels):
    t = (labels[0], labels[1])
    for x in labels[2:]:
        t = (t, x)
    return t


def base_height(tree, alternate=False):
    assignment = ({frozenset([2, 3]): Q(1, 2), frozenset([1, 2, 3]): Q(1)}
                  if alternate else {frozenset([1, 2]): Q(1), frozenset([3, 4]): Q(1)})
    assignment.update({frozenset([1, 2, 3, 4]): Q(3), frozenset(range(5)): Q(4)})
    return {v: assignment.get(tree.clade[v], Q(10+len(tree.clade[v])))
            for v in tree.internal}


def main():
    counts = {'binary_shapes': 0, 'triple_families': 0, 'subtree_identities': 0,
              'minimum_cost_checks': 0, 'all_k_counterexamples': []}
    rng = random.Random(20261129)
    for n in range(3, 6):
        triples = list(combinations(range(n), 3))
        for nested in binary_trees(tuple(range(n))):
            tree = RootedTree(nested)
            counts['binary_shapes'] += 1
            full = [tree.triple_row(s) for s in triples]
            heights = {v: Q(len(tree.clade[v])) for v in tree.internal}
            for s, (u, v, c) in zip(triples, full):
                assert tree.subtree_weight(s, heights) == heights[u] + c*heights[v]
                counts['subtree_identities'] += 1
            for mask in range(1 << len(full)):
                inds = [i for i in range(len(full)) if mask >> i & 1]
                rows = [full[i] for i in inds]
                result = analyze(tree.internal, rows)
                validate_certificate(tree.internal, rows, result)
                rank = len(independent_rows([vector(tree.internal, row) for row in rows]))
                assert rank == result['rank']
                chosen = minimum_weight_basis(tree.internal, rows)
                assert len(chosen) == rank
                assert len(independent_rows([vector(tree.internal, rows[i]) for i in chosen])) == rank
                counts['triple_families'] += 1
            # Both row-wise consistency and recovery from exact observations.
            values = [tree.subtree_weight(s, heights) for s in triples]
            result = analyze(tree.internal, full, values)
            if result['injective']:
                assert result['heights'] == heights
            if n <= 4:
                costs = [Q(rng.randrange(1, 11)) for _ in full]
                chosen = minimum_weight_basis(tree.internal, full, costs)
                rank = result['rank']
                brute = min(sum(costs[i] for i in inds)
                            for inds in combinations(range(len(full)), rank)
                            if len(independent_rows([vector(tree.internal, full[i]) for i in inds])) == rank)
                assert sum(costs[i] for i in chosen) == brute
                counts['minimum_cost_checks'] += 1
    for nested in [(0, 1, 2, 3, 4), ((0, 1, 2), (3, 4)), (0, (1, 2, 3, 4)),
                   ((0, 1), 2, (3, 4)), ((0, 1, 2), 3, 4)]:
        tree = RootedTree(nested)
        triples = list(combinations(range(5), 3))
        full = [tree.triple_row(s) for s in triples]
        heights = {v: Q(len(tree.clade[v])) for v in tree.internal}
        for s, (u, v, c) in zip(triples, full):
            assert tree.subtree_weight(s, heights) == heights[u]+c*heights[v]
            counts['subtree_identities'] += 1
        for _ in range(64):
            rows = [row for row in full if rng.randrange(2)]
            result = analyze(tree.internal, rows)
            validate_certificate(tree.internal, rows, result)
            assert result['rank'] == len(independent_rows([vector(tree.internal, row) for row in rows]))
            counts['triple_families'] += 1
    # Minimum binary counterexamples, using actual cut-edge subtree weights.
    base = (0, ((1, 2), (3, 4)))
    alternate = (0, ((1, (2, 3)), 4))
    base_triples = [(0, 1, 2), (0, 2, 4), (1, 2, 4), (1, 3, 4)]
    for n in range(5, 16):
        t, u = base, alternate
        observations = list(base_triples)
        for x in range(5, n):
            t, u = (t, x), (u, x)
            observations.append((0, 1, x))
        T, U = RootedTree(t), RootedTree(u)
        h, g = base_height(T), base_height(U, True)
        assert [T.subtree_weight(s, h) for s in observations] == [U.subtree_weight(s, g) for s in observations]
        assert len(observations) == n-1
        assert analyze(T.internal, [T.triple_row(s) for s in observations])['injective']
    for k in range(4, 9):
        anchors = tuple(range(5, 5+2*k-2))
        T, U = RootedTree((base, caterpillar(anchors))), RootedTree((alternate, caterpillar(anchors)))
        h, g = base_height(T), base_height(U, True)
        calibration = list(combinations((0,)+anchors, k))
        basis = independent_rows([T.weight_row(s) for s in calibration])
        assert len(basis) == len(anchors)
        B = anchors[:k-3]
        chosen = [calibration[i] for i in basis] + [B+s for s in base_triples]
        M = [T.weight_row(s) for s in chosen]
        assert len(independent_rows(M)) == len(T.internal) == len(chosen)
        assert [T.subtree_weight(s, h) for s in chosen] == [U.subtree_weight(s, g) for s in chosen]
        common = T.subtree_weight(B+(0,), h)
        assert [T.subtree_weight(B+s, h)-common for s in base_triples] == [5, 7, 4, 4]
        counts['all_k_counterexamples'].append(dict(k=k, n=len(T.leaf), observations=len(chosen),
                                                    calibration_candidates=len(calibration),
                                                    calibration_basis=basis))
    counts['status'] = 'passed; exact rational arithmetic; no Lean invocation'
    out = Path(__file__).with_name('observed-checks.json')
    out.write_text(json.dumps(counts, indent=2)+'\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
