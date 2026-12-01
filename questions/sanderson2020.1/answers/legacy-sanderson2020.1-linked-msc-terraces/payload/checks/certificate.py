#!/usr/bin/env python3
"""Exact certificates for linked rooted-triple MSC terraces.

No floating-point feasibility decision is accepted. This small reference solver
enumerates independent column subsets using rational Gaussian elimination.
For larger instances, replace the search with an LP solver and retain the exact
certificate verification below. Trees are nested binary tuples/lists with
distinct integer leaves. A cover is a nonempty list of distinct-leaf triples.
"""
from fractions import Fraction as Q
from itertools import combinations
import argparse
import json


def leaves(tree):
    if isinstance(tree, int) and not isinstance(tree, bool):
        return (tree,)
    if not isinstance(tree, (tuple, list)) or len(tree) != 2:
        raise ValueError("A tree must be an integer leaf or a pair of subtrees")
    out = leaves(tree[0]) + leaves(tree[1])
    if len(set(out)) != len(out):
        raise ValueError("Tree leaves must be distinct")
    return out


def internal_clades(tree):
    all_leaves = frozenset(leaves(tree))
    clades = []
    def visit(t):
        if isinstance(t, int):
            return frozenset([t])
        s = visit(t[0]) | visit(t[1])
        if s != all_leaves:
            clades.append(s)
        return s
    visit(tree)
    return tuple(sorted(clades, key=lambda x: (len(x), tuple(sorted(x)))))


def incidence(tree, cover):
    taxa = frozenset(leaves(tree))
    if not cover:
        raise ValueError("At least one observed triple is required by this interface")
    clades = internal_clades(tree)
    labels, rows = [], []
    for triple in cover:
        if len(triple) != 3 or len(set(triple)) != 3 or not set(triple) <= taxa:
            raise ValueError("Every covered triple needs three distinct tree leaves")
        a, b, c = sorted(triple)
        possibilities = [(a, b, c), (a, c, b), (b, c, a)]
        displayed = []
        for k, (x, y, z) in enumerate(possibilities):
            row = tuple(int(x in e and y in e and z not in e) for e in clades)
            if any(row):
                displayed.append((k, row))
        if len(displayed) != 1:
            raise ValueError("A binary input tree must resolve each covered triple")
        k, row = displayed[0]
        labels.append(k)
        rows.append(row)
    return tuple(labels), tuple(rows), clades


def checked_matrix(A):
    if not A or not A[0] or any(len(row) != len(A[0]) for row in A):
        raise ValueError("The reference interface requires a nonempty rectangular matrix")
    if any(x not in (0, 1) for row in A for x in row):
        raise ValueError("Incidence matrices must be binary")
    return tuple(tuple(Q(x) for x in row) for row in A)


def matmul(A, B):
    if not A or not B or len(A[0]) != len(B):
        raise ValueError("Incompatible matrix dimensions")
    return tuple(tuple(sum((A[i][k] * B[k][j] for k in range(len(B))), Q(0))
                       for j in range(len(B[0]))) for i in range(len(A)))


def matvec(A, x):
    return tuple(sum((a * b for a, b in zip(row, x)), Q(0)) for row in A)


def independent_solution(B, target, indices):
    """Return the unique solution on a column-independent support, or None."""
    k = len(indices)
    M = [[Q(row[j]) for j in indices] + [Q(t)] for row, t in zip(B, target)]
    pivot = 0
    for col in range(k):
        pick = next((r for r in range(pivot, len(M)) if M[r][col]), None)
        if pick is None:
            return None
        M[pivot], M[pick] = M[pick], M[pivot]
        d = M[pivot][col]
        M[pivot] = [x / d for x in M[pivot]]
        for r in range(len(M)):
            if r != pivot and M[r][col]:
                d = M[r][col]
                M[r] = [x - d * y for x, y in zip(M[r], M[pivot])]
        pivot += 1
    if any(all(x == 0 for x in row[:k]) and row[k] != 0 for row in M):
        return None
    vals = [M[i][-1] for i in range(k)]
    if any(x < 0 for x in vals):
        return None
    out = [Q(0)] * len(B[0])
    for j, x in zip(indices, vals):
        out[j] = x
    out = tuple(out)
    assert matvec(B, out) == tuple(target)
    return out


def cone_coordinates(B, target):
    """Exact feasibility; independent-support enumeration is complete by conic Caratheodory."""
    if not any(target):
        return (Q(0),) * len(B[0])
    # A nonnegative representation of a binary target cannot use columns whose
    # positive entries occur at a zero coordinate of that target.
    usable = [j for j in range(len(B[0]))
              if any(row[j] for row in B)
              and all(target[i] or not row[j] for i, row in enumerate(B))]
    for size in range(1, min(len(B), len(usable)) + 1):
        for support in combinations(usable, size):
            solution = independent_solution(B, target, support)
            if solution is not None:
                return solution
    return None


def factorization(A, B):
    """Find nonnegative C with A = B*C, or one excluded A-column."""
    columns = []
    for j in range(len(A[0])):
        target = tuple(row[j] for row in A)
        coeff = cone_coordinates(B, target)
        if coeff is None:
            return None, j
        columns.append(coeff)
    C = tuple(tuple(columns[j][i] for j in range(len(columns)))
              for i in range(len(B[0])))
    assert matmul(B, C) == A and all(x >= 0 for row in C for x in row)
    return C, None


def cone_certificate(A, B):
    A, B = checked_matrix(A), checked_matrix(B)
    if len(A) != len(B):
        raise ValueError("Both matrices must use the same observation rows")
    C, fail = factorization(A, B)
    if C is None:
        return {"equal": False, "failed_direction": "A in cone(B)", "column": fail}
    D, fail = factorization(B, A)
    if D is None:
        return {"equal": False, "failed_direction": "B in cone(A)", "column": fail}
    return {"equal": True, "C": C, "D": D}


def positive_transport(A, B, C, D, x):
    """Exact constructive witness from the paper, with every postcondition checked."""
    A, B = checked_matrix(A), checked_matrix(B)
    x = tuple(map(Q, x))
    if len(x) != len(A[0]) or any(a <= 0 for a in x):
        raise ValueError("Source lengths must be strictly positive and correctly sized")
    if matmul(B, C) != A or matmul(A, D) != B or any(a < 0 for M in (C, D) for row in M for a in row):
        raise ValueError("Invalid cone certificate")
    r = matvec(D, (Q(1),) * len(B[0]))
    eps = 1 / (1 + sum((rj / xj for rj, xj in zip(r, x)), Q(0)))
    residual = tuple(xj - eps * rj for xj, rj in zip(x, r))
    y = tuple(z + eps for z in matvec(C, residual))
    assert eps > 0 and all(z > 0 for z in residual) and all(z > 0 for z in y)
    assert matvec(B, y) == matvec(A, x)
    return y


def compare_trees(tree_A, tree_B, cover):
    if set(leaves(tree_A)) != set(leaves(tree_B)):
        raise ValueError("Candidate trees must have the same leaf set")
    labels_A, A, clades_A = incidence(tree_A, cover)
    labels_B, B, clades_B = incidence(tree_B, cover)
    if labels_A != labels_B:
        return {"equal": False, "reason": "different displayed rooted triples"}
    result = cone_certificate(A, B)
    return {**result, "labels": labels_A, "A": A, "B": B,
            "clades_A": [sorted(c) for c in clades_A],
            "clades_B": [sorted(c) for c in clades_B]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", help="JSON with tree_A, tree_B, cover")
    args = ap.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    print(json.dumps(compare_trees(data["tree_A"], data["tree_B"], data["cover"]),
                     default=str, indent=2))


if __name__ == "__main__":
    main()
