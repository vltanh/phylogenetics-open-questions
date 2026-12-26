"""Exact small-instance searches. Trees are rooted just inside a common external anchor."""
from itertools import combinations
from math import comb

from verify import clades, leaves, node, nontrivial_splits, optimize, restrict


def parts(tree):
    return sorted(clades(tree), key=lambda c: (len(c), tuple(sorted(c))))


def insert(tree, label, edge):
    if leaves(tree) == edge:
        return node(tree, label)
    a, b = tree
    if edge <= leaves(a):
        return node(insert(a, label, edge), b)
    return node(a, insert(b, label, edge))


def rf_half(a, b):
    return len(nontrivial_splits(a) - nontrivial_splits(b))


def placement_map(base, x):
    return {insert(base, x, e): e for e in parts(base)}


def quartet(tree, q):
    for side in nontrivial_splits(tree):
        pair = side & q
        if len(pair) == 2:
            return frozenset((pair, q - pair))
    raise ValueError("A binary tree must resolve every four-set")


def all_labels(tree):
    return leaves(tree) | {None}


def quartet_cost(ref, candidate):
    """None denotes the observed anchor."""
    assert leaves(ref) == leaves(candidate)
    return sum(quartet(ref, q) != quartet(candidate, q)
               for q in map(frozenset, combinations(all_labels(ref), 4)))


def costs(ref, candidate):
    n = len(all_labels(ref))
    return [[min(len(a ^ b), n-len(a ^ b)) for b in nontrivial_splits(candidate)]
            for a in nontrivial_splits(ref)]


def matching_cost(ref, candidate):
    """Integer Hungarian algorithm with a dummy column and shortest augmenting paths."""
    assert leaves(ref) == leaves(candidate)
    table = costs(ref, candidate)
    size = len(table)
    u, v, row, prev = ([0]*(size+1) for _ in range(4))
    for i in range(1, size+1):
        row[0] = i
        seen = set()
        slack = [float('inf')]*(size+1)
        j = 0
        while row[j]:
            seen.add(j)
            update = float('inf')
            nxt = None
            for t in range(1, size+1):
                if t in seen:
                    continue
                reduced = table[row[j]-1][t-1] - u[row[j]] - v[t]
                if reduced < slack[t]:
                    slack[t], prev[t] = reduced, j
                if slack[t] < update:
                    update, nxt = slack[t], t
            for t in range(size+1):
                if t in seen:
                    u[row[t]] += update
                    v[t] -= update
                else:
                    slack[t] -= update
            j = nxt
        while j:
            row[j] = row[prev[j]]
            j = prev[j]
    assert -v[0] == sum(table[row[t]-1][t-1] for t in range(1, size+1))
    return -v[0]


def loss_floor(d, r):
    """Minimum number of observed triples crossing distinct blocks of a placement path."""
    return comb(d+2, 3) + (r-d-2)*comb(d+1, 2)


def minimum(ref, base, objective):
    """Return cost, minimizer and a certificate from the initial completion."""
    retained = leaves(base)
    assert retained <= leaves(ref) and len(retained) >= 2
    missing = sorted(leaves(ref)-retained)
    edges = parts(base)
    r, n = len(retained)+1, len(leaves(ref))+1
    guide = optimize(ref, base)
    forced = rf_half(ref, guide)
    if objective == 'matching':
        score = lambda tree: matching_cost(ref, tree)
        lower = forced
        upper = forced*(n//2)
    elif objective == 'quartet':
        score = lambda tree: quartet_cost(ref, tree)
        lower = quartet_cost(restrict(ref, retained), base)
        upper = comb(n, 4)-comb(r, 4)-len(missing)*comb(r, 3)
    else:
        raise ValueError(objective)
    maps = {x: placement_map(base, x) for x in missing}
    singles = {(x, e): insert(base, x, e) for x in missing for e in edges}
    options = {}
    extra = {}
    best_tree = guide
    if objective == 'quartet':
        greedy = base
        for x in missing:
            local = restrict(ref, retained | {x})
            unary = {e: sum(quartet(local, q) != quartet(singles[x, e], q)
                            for q in (frozenset(t) | {x}
                                      for t in combinations(all_labels(base), 3)))
                     for e in edges}
            first = min(unary, key=unary.get)
            attachment = next(a for a in parts(greedy) if a & retained == first)
            greedy = insert(greedy, x, attachment)
            lower += unary[first]
            for e in edges:
                d = rf_half(singles[x, first], singles[x, e])
                assert loss_floor(d, r) <= unary[first] + unary[e]
                extra[x, e] = unary[e]-unary[first]
            options[x] = sorted(edges, key=unary.get)
        upper += lower
        best_tree = min((guide, greedy), key=score)
    else:
        cap = score(guide)
        for x in missing:
            local = restrict(ref, retained | {x})
            options[x] = []
            for e in edges:
                extra[x, e] = 0
                if rf_half(local, singles[x, e]) <= cap:
                    options[x].append(e)
    best = score(best_tree)
    assert lower <= best <= upper
    certificate = lower, best, upper

    def visit(tree, i, excess):
        nonlocal best, best_tree
        if lower + excess >= best:
            return
        if i == len(missing):
            value = score(tree)
            if value < best:
                best, best_tree = value, tree
            return
        x = missing[i]
        for edge in parts(tree):
            candidate = insert(tree, x, edge)
            projected = restrict(candidate, retained | {x})
            at = maps[x][projected]
            if at not in options[x]:
                continue
            if objective == 'matching':
                if rf_half(restrict(ref, leaves(candidate)), candidate) >= best:
                    continue
            visit(candidate, i+1, excess + extra[x, at])

    visit(base, 0, 0)
    assert restrict(best_tree, retained) == base and lower <= best <= certificate[1]
    return best, best_tree, certificate
