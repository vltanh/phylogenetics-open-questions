"""Exact leaf-budget optimization for rooted triplet collections."""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
import json


class Incompatible(ValueError):
    """No tree displays every input triplet."""


def build(taxa, triplets):
    taxa = tuple(sorted(taxa))
    if not taxa:
        raise ValueError("a tree must retain at least one taxon")
    if len(taxa) == 1:
        return taxa[0]
    parent = {x: x for x in taxa}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    relevant = [t for t in triplets if set(t[:3]) <= set(taxa)]
    for a, b, c, _ in relevant:
        parent[find(a)] = find(b)
    groups = {}
    for x in taxa:
        groups.setdefault(find(x), []).append(x)
    if len(groups) == 1:
        raise Incompatible("The triplets are incompatible")
    return tuple(build(group, relevant) for group in sorted(groups.values()))


def leaves(tree):
    if isinstance(tree, int):
        return frozenset([tree])
    return frozenset().union(*(leaves(c) for c in tree))


def clusters(tree):
    if isinstance(tree, int):
        return [leaves(tree)]
    return [leaves(tree)] + [C for child in tree for C in clusters(child)]


def prune(tree, selected):
    if isinstance(tree, int):
        return tree if tree in selected else None
    children = [p for child in tree if (p := prune(child, selected)) is not None]
    if not children:
        return None
    return children[0] if len(children) == 1 else tuple(children)


def score(tree, triplets):
    if tree is None:
        return Fraction(0)
    selected, hierarchy = leaves(tree), clusters(tree)
    return sum((w for a, b, c, w in triplets if {a, b, c} <= selected
                and any(a in C and b in C and c not in C for C in hierarchy)), Fraction(0))


def mass(selected, triplets):
    return sum((w for a, b, c, w in triplets if {a, b, c} <= set(selected)), Fraction(0))


def newick(tree):
    return str(tree) if isinstance(tree, int) else '(' + ','.join(map(newick, tree)) + ')'


def dense(taxa, k, triplets):
    """Best rooted split on each nonempty subset up to the leaf budget."""
    table = {}
    for x in taxa:
        table[frozenset({x})] = (Fraction(0), x)
    for size in range(2, k + 1):
        for labels in combinations(sorted(taxa), size):
            S = frozenset(labels)
            active = [(x, y, z, w) for x, y, z, w in triplets if {x, y, z} <= S]
            for r in range(size - 1):
                for rest in combinations(labels[1:], r):
                    A = frozenset((labels[0], *rest))
                    B = S - A
                    left, L = table[A]
                    right, R = table[B]
                    val = left + right + sum(w for x, y, z, w in active
                                             if (x in A) == (y in A) != (z in A))
                    if S not in table or val > table[S][0]:
                        table[S] = val, (L, R)
    return max((v for s, v in table.items() if len(s) == k), key=lambda v: v[0])


def peel(selected, triplets):
    """Use an outgroup whose gain covers at least a third of the removed mass."""
    rest = set(selected)
    order = []
    while len(rest) > 1:
        credit = dict.fromkeys(rest, Fraction(0))
        for x, y, z, w in triplets:
            if {x, y, z} <= rest:
                credit[x] -= w
                credit[y] -= w
                credit[z] += 2 * w
        a = max(sorted(rest), key=credit.get)
        assert credit[a] >= 0
        order.append(a)
        rest.remove(a)
    tree = rest.pop()
    for x in reversed(order):
        tree = (x, tree)
    return tree


EMPTY = frozenset()


def trace(H, A):
    return frozenset(X & A for X in H)


def glue(U, H, V, K):
    """Amalgamate two padded hierarchies with the same trace on the overlap."""
    C = U & V
    assert trace(H, C) == trace(K, C)
    high = {a & C: a for a in sorted(H, key=len)}
    low = {b & C: b for b in sorted(K, key=len, reverse=True)}
    result = {EMPTY, U | V}
    result.update(frozenset({x}) for x in U | V)
    for a in H:
        result.add(a | low[a & C] if a & C else a)
    for b in K:
        result.add(b | high[b & C] if b & C else b)
    F = frozenset(result)
    assert trace(F, U) == H and trace(F, V) == K
    return F


def read_tree(S, H):
    if len(S) == 1:
        return next(iter(S))
    parts = [a for a in H if a and a < S and not any(a < b < S for b in H)]
    assert len(parts) >= 2 and sum(map(len, parts)) == len(S)
    return tuple(read_tree(a, H) for a in sorted(parts, key=min))


def partitions(labels):
    if not labels:
        yield ()
        return
    first = frozenset({labels[0]})
    for p in partitions(labels[1:]):
        yield (first,) + p
        for i, part in enumerate(p):
            yield p[:i] + (part | first,) + p[i+1:]


@lru_cache(maxsize=None)
def families(S):
    """All hierarchies on a retained subset of a bag, including the empty case."""
    if len(S) <= 1:
        return (frozenset({S, EMPTY}),)
    return tuple(frozenset({S, EMPTY}).union(*branches)
                 for p in partitions(tuple(sorted(S))) if len(p) > 1
                 for branches in product(*(families(T) for T in p)))


def decomposition(taxa, triplets):
    """Eliminate a minimum-degree taxon, making its remaining neighbours a clique."""
    adj = {x: set() for x in taxa}
    for x, y, z, _ in triplets:
        adj[x].update([y, z])
        adj[y].update([x, z])
        adj[z].update([x, y])
    order, bags = [], {}
    while adj:
        u = min(adj, key=lambda x: (len(adj[x]), x))
        N = adj.pop(u)
        bags[u] = frozenset({u} | N)
        order.append(u)
        for v in N:
            adj[v].remove(u)
            adj[v].update(N - {v})
    index = {u: i for i, u in enumerate(order)}
    bags[None] = EMPTY
    children = {v: [] for v in bags}
    tasks = {v: [] for v in bags}
    for v in order:
        parent = min(bags[v] - {v}, key=index.get, default=None)
        children[parent].append(v)
    for row in triplets:
        u = min(row[:3], key=index.get)
        assert set(row[:3]) <= bags[u]
        tasks[u].append(row)
    return order + [None], bags, children, tasks


def improve(table, key, value):
    if key not in table or value[0] > table[key][0]:
        table[key] = value


def sparse(taxa, k, triplets):
    """Join exact rows with the same selected separator and restricted hierarchy."""
    order, bags, children, tasks = decomposition(taxa, triplets)
    tables = {}
    domains = {}
    for u in order:
        B = bags[u]
        V = B
        table = {}
        for j in range(min(k, len(B)) + 1):
            for selected in combinations(sorted(B), j):
                A = frozenset(selected)
                for G in families(A):
                    weight = sum((w for x, y, z, w in tasks[u] if {x, y, z} <= A
                                  and any(x in X and y in X and z not in X for X in G)), Fraction(0))
                    table[A, G, j] = (weight, A, G)
        for child in children[u]:
            U = domains.pop(child)
            D = U & V
            assert D <= B and D <= bags[child]
            grouped = {}
            for (s, H, i), value in tables.pop(child).items():
                T = s & D
                improve(grouped.setdefault((T, trace(H, T)), {}), i, value)
            joined = {}
            for (A, G, j), (r, Y, K) in table.items():
                T = A & D
                for i, (l, X, H) in grouped.get((T, trace(G, T)), {}).items():
                    n = i + j - len(T)
                    if n > k:
                        continue
                    key = (A, G, n)
                    if key not in joined or l + r > joined[key][0]:
                        assert X & Y == T and len(X | Y) == n
                        joined[key] = (l + r, X | Y, glue(X, H, Y, K))
            table, V = joined, U | V
        tables[u], domains[u] = table, V
    answer, S, H = tables[None][EMPTY, frozenset({EMPTY}), k]
    tree = read_tree(S, H)
    assert frozenset(clusters(tree)) | {EMPTY} == H
    return answer, tree


def solve(data):
    taxa = data["taxa"]
    if any(type(x) is not int or x < 0 for x in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("Taxa must be distinct nonnegative integers")
    k = data["leaves"]
    if type(k) is not int or not 1 <= k <= len(taxa):
        raise ValueError("Leaf budget outside its feasible range")
    triplets = []
    for row in data["triplets"]:
        if len(row) not in (3, 4):
            raise ValueError("Expected [left, right, out, optional_weight]")
        a, b, c = row[:3]
        w = Fraction(str(row[3])) if len(row) == 4 else Fraction(1)
        if (any(type(x) is not int for x in (a, b, c)) or len({a, b, c}) != 3 or
                not {a, b, c} <= set(taxa) or w < 0):
            raise ValueError("Use distinct listed taxa and nonnegative weights")
        triplets.append((a, b, c, w))
    method = data.get("method", "auto")
    if method not in ("auto", "dense", "sparse"):
        raise ValueError("Use auto, dense or sparse")
    result = {}
    if method == "auto":
        try:
            witness = build(taxa, triplets)
        except Incompatible:
            width = max(map(len, decomposition(taxa, triplets)[1].values()))
            method = "sparse" if width <= 5 and k >= width else "dense"
        else:
            method = "compatible"
            best = max(combinations(sorted(taxa), k), key=lambda S: mass(S, triplets))
            tree = prune(witness, frozenset(best))
            value = mass(best, triplets)
            result["compatibility_witness_newick"] = newick(witness) + ";"
    if method == "sparse":
        value, tree = sparse(taxa, k, triplets)
    elif method == "dense":
        value, tree = dense(taxa, k, triplets)
    selected = leaves(tree)
    assert len(selected) == k and value == score(tree, triplets)
    result.update(status="exact optimum", method=method, selected_taxa=sorted(selected),
                  score=str(value), tree_newick=newick(tree) + ";")
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    args = parser.parse_args()
    with open(args.input) as f:
        print(json.dumps(solve(json.load(f)), indent=2))
