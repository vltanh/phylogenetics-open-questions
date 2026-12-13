"""Exact, streamed SPR neighborhood scoring for unit-edge phylogenetic trees.

Taxa are integers 0,...,n-1. Other integers label internal vertices. A tree
is a dict from vertex to its set of neighbors. The pair dictionary A contains
the total weighted posterior leaf distance, and W is its total positive weight.
The score W*sum d^2-2*sum A*d omits the same posterior constant for all moves.
"""
from itertools import combinations


def pair(u, v):
    return (u, v) if u < v else (v, u)


def link(tree, u, v):
    tree.setdefault(u, set()).add(v)
    tree.setdefault(v, set()).add(u)


def unlink(tree, u, v):
    tree[u].remove(v)
    tree[v].remove(u)


def edges(tree):
    return [(u, v) for u in tree for v in tree[u] if u < v]


def rooted(tree, root):
    order = [root]
    parent = {root: None}
    depth = {root: 0}
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    return order, parent, depth


def distances(tree, n):
    out = {}
    for i in range(n):
        depth = rooted(tree, i)[2]
        for j in range(i+1, n):
            out[i, j] = depth[j]
    return out


def score(tree, n, weight, sums):
    return sum(weight*d*d - 2*sums[ij]*d for ij, d in distances(tree, n).items())


def copy_tree(tree):
    return {v: set(nbr) for v, nbr in tree.items()}


def cut(tree, s, t):
    # Suppress the source vertex t on the residual side.
    forest = copy_tree(tree)
    unlink(forest, s, t)
    u, v = forest.pop(t)
    forest[u].remove(t)
    forest[v].remove(t)
    link(forest, u, v)
    residual = {x: forest[x] for x in rooted(forest, u)[0]}
    return forest, residual, pair(u, v)


def apply(tree, move):
    s, t, (u, v) = move
    forest, _, _ = cut(tree, s, t)
    unlink(forest, u, v)
    link(forest, u, t)
    link(forest, v, t)
    link(forest, s, t)
    return forest


def all_moves(tree, n, weight, sums):
    """Yield (move, score, is_NNI, is_identity) for every directed cut/graft."""
    for t in tree:
        if t < n:
            continue
        for s in tree[t]:
            forest, residual, old = cut(tree, s, t)
            from_s = rooted(forest, s)[2]
            pruned = [i for i in from_s if i < n]
            kept = [j for j in residual if j < n]
            grafts = edges(residual)
            base = 0
            for x in pruned:
                depth = rooted(forest, x)[2]
                for y in pruned:
                    if x < y:
                        d = depth[y]
                        base += weight*d*d - 2*sums[x,y]*d

            linear = dict.fromkeys(kept, 0)
            for x in pruned:
                a = from_s[x]+1
                for j in kept:
                    A = sums[pair(x, j)]
                    base += weight*a*a - 2*A*a
                    linear[j] += weight*a - A

            crossing = dict.fromkeys(grafts, 0)
            cross_score = dict.fromkeys(grafts, 0)
            for j in kept:
                order, parent, depth = rooted(residual, j)
                mass = dict.fromkeys(order, 0)
                for k in kept:
                    if j < k:
                        d = depth[k]
                        A = sums[j,k]
                        base += weight*d*d - 2*A*d
                        mass[k] = weight*(2*d+1) - 2*A
                for u in reversed(order[1:]):
                    v = parent[u]
                    e = pair(u, v)
                    crossing[e] += mass[u]
                    mass[v] += mass[u]
                    h = 1 + min(depth[u], depth[v])
                    cross_score[e] += len(pruned)*weight*h*h + 2*linear[j]*h
            for e in grafts:
                yield (s,t,e), base+crossing[e]+cross_score[e], bool(set(e)&set(old)) and e!=old, e==old


def descend(tree, n, weight, sums, mode="SPR"):
    """Strict best-improvement descent with deterministic lexicographic ties."""
    if mode not in {"SPR", "NNI"}:
        raise ValueError("unknown move type")
    value = score(tree, n, weight, sums)
    history = []
    while True:
        candidates = ((v,m) for m,v,nni,same in all_moves(tree,n,weight,sums)
                      if not same and (mode=="SPR" or nni) and v<value)
        best = min(candidates, default=None)
        if best is None:
            return tree, value, history
        value, move = best
        history.append(move)
        tree = apply(tree, move)


def add_leaf(tree, leaf, fork, graft):
    result = copy_tree(tree)
    u, v = graft
    unlink(result, u, v)
    link(result, u, fork)
    link(result, v, fork)
    link(result, leaf, fork)
    return result
