#!/usr/bin/env python3
"""Recognize and reconstruct complete binary cumulative parsimony alignments.

Input: one distinct binary character per line, including both complements.
For k >= 1 and n >= 2*k+5, return the unique unrooted binary tree if the
input is exactly A_{<=k}(T); otherwise raise ValueError. The graph argument
uses the cited Qian--Wu--Xie injectivity theorem and is a research checkpoint,
not a standalone Lean target. Leaf labels in output are 1-based.
"""
from bisect import bisect_left
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json


def cutoff_count(n, k):
    """Sum coefficients of 2*P_(n-2)(x) + 2*x*P_(n-3)(x)."""
    def choose(a, b):
        return comb(a, b) if 0 <= b <= a else 0
    return sum(2**(j+1) * choose(n-1-j, j)
               + (2**j * choose(n-1-j, j-1) if j else 0)
               for j in range(k+1))


def validate_alignment(alignment, k):
    if not alignment:
        raise ValueError('The alignment must be nonempty.')
    n = len(alignment[0])
    if k < 1 or n < 2*k+5:
        raise ValueError('The reconstruction regime is k>=1 and n>=2k+5.')
    if len(alignment) != cutoff_count(n, k):
        raise ValueError('Wrong number of characters for a complete binary cutoff.')
    if any(len(f) != n or any(b not in '01' for b in f) for f in alignment):
        raise ValueError('Every character must be binary and have the same length.')
    ordered = sorted(alignment)
    if any(a == b for a, b in zip(ordered, ordered[1:])):
        raise ValueError('Duplicate characters are not allowed.')
    # Sorting/binary search avoids reliance on probabilistic hash complexity.
    # log_2(L)<=n for distinct binary words, so this costs O(n^2 L) symbols.
    translation = str.maketrans('01', '10')
    for f in ordered:
        other = f.translate(translation)
        index = bisect_left(ordered, other)
        if index == len(ordered) or ordered[index] != other:
            raise ValueError('A complete cutoff must contain both complements.')
    return ordered


def add_edge(graph, a, b):
    graph.setdefault(a, set()).add(b)
    graph.setdefault(b, set()).add(a)


def binary_topology(graph, labels):
    leaves = set(labels)
    if set(graph) & leaves != leaves:
        return False
    if any(len(vs) != (1 if u in leaves else 3) for u, vs in graph.items()):
        return False
    if any(u not in graph.get(v, ()) for u, vs in graph.items() for v in vs):
        return False
    if sum(map(len, graph.values())) != 2*(len(graph)-1):
        return False
    seen, todo = set(), [labels[0]]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(graph[u])
    return len(seen) == len(graph)


def score_program(graph, labels):
    """Root at an internal vertex; compile one linear Fitch traversal."""
    positions = {a: i for i, a in enumerate(labels)}
    root = next(u for u in graph if u not in positions)
    parent, order = {root: None}, [root]
    for u in order:
        for v in graph[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    slots = {u: i for i, u in enumerate(reversed(order))}
    program = []
    for u in reversed(order):
        program.append((positions.get(u), tuple(slots[v] for v in graph[u]
                                                if v != parent[u])))
    return program


def parsimony_score(program, character):
    masks, score = [], 0
    for position, children in program:
        if position is not None:
            masks.append(1 if character[position] == '0' else 2)
            continue
        state = masks[children[0]]
        for child in children[1:]:
            other = masks[child]
            shared = state & other
            score += not shared
            state = shared or state | other
        masks.append(state)
    return score


def from_splits(alignment, labels):
    """Buneman reconstruction as a laminar hierarchy away from one anchor."""
    anchor = labels[0]
    clusters = {frozenset(a for a, state in zip(labels, f) if state != f[0])
                for f in alignment}
    clusters.discard(frozenset())
    full = frozenset(labels[1:])
    if (len(clusters) != 2*len(labels)-3 or full not in clusters
            or any(frozenset((a,)) not in clusters for a in labels[1:])):
        raise ValueError('The score-one split system is incomplete.')
    for a, b in combinations(clusters, 2):
        if a & b and not (a <= b or b <= a):
            raise ValueError('The score-one split system is incompatible.')
    ordered = sorted(clusters, key=lambda c: (len(c), tuple(sorted(c))))
    ids, next_internal = {}, -1
    for cluster in ordered:
        if len(cluster) == 1:
            ids[cluster] = next(iter(cluster))
        else:
            ids[cluster] = next_internal
            next_internal -= 1
    graph = {}
    add_edge(graph, anchor, ids[full])
    for cluster in ordered:
        if cluster != full:
            parent = min((c for c in ordered if cluster < c), key=len)
            add_edge(graph, ids[cluster], ids[parent])
    if not binary_topology(graph, labels):
        raise ValueError('The score-one hierarchy is not a binary tree.')
    return graph


def choose_cherry(alignment, k):
    n = len(alignment[0])
    correlations = [[0]*n for _ in range(n)]
    for f in alignment:
        for a in range(n):
            row, state = correlations[a], f[a]
            for b in range(a+1, n):
                row[b] += 1 if state == f[b] else -1
    ceiling = 2**(k+1) * comb(n-2-k, k)
    for a in range(n):
        for b in range(a+1, n):
            if correlations[a][b] == ceiling:
                return a, b
    raise ValueError('No pair attains the required cherry correlation.')


def attach_cherry(graph, edge, a, b):
    out = {u: set(vs) for u, vs in graph.items()}
    u, v = edge
    out[u].remove(v)
    out[v].remove(u)
    attach = min(out)-1
    cherry = attach-1
    for x, y in ((u, attach), (v, attach), (attach, cherry), (cherry, a), (cherry, b)):
        add_edge(out, x, y)
    return out


def reconstruct(alignment, k, labels=None, trace=None):
    alignment = validate_alignment(alignment, k)
    n = len(alignment[0])
    if labels is None:
        labels = tuple(range(n))
    else:
        labels = tuple(labels)
    if len(labels) != n or len(set(labels)) != n or any(a < 0 for a in labels):
        raise ValueError('Leaf labels must be distinct nonnegative integers.')
    if trace is None:
        trace = []
    record = dict(leaves=n, cutoff=k, characters=len(alignment),
                  candidate_attachments=0, membership_scores=0)
    trace.append(record)
    if k == 1:
        graph = from_splits(alignment, labels)
        program = score_program(graph, labels)
        for f in alignment:
            record['membership_scores'] += 1
            if parsimony_score(program, f) > 1:
                raise ValueError('The reconstructed split tree fails membership.')
        record['certificate'] = 'binary topology; full input membership; exact cardinality'
        return graph
    a, b = choose_cherry(alignment, k)
    record['chosen_cherry'] = [labels[a]+1, labels[b]+1]
    keep = [i for i in range(n) if i != a and i != b]
    reduced = [''.join(f[i] for i in keep) for f in alignment if f[a] == '0' and f[b] == '1']
    # Complement closure checked above proves this bound for arbitrary input.
    assert 2*len(reduced) <= len(alignment)
    minor = reconstruct(reduced, k-1, [labels[i] for i in keep], trace)
    accepted = None
    edges = sorted((u, v) for u in minor for v in minor[u] if u < v)
    for edge in edges:
        candidate = attach_cherry(minor, edge, labels[a], labels[b])
        record['candidate_attachments'] += 1
        program = score_program(candidate, labels)
        passes = True
        for f in alignment:
            record['membership_scores'] += 1
            if parsimony_score(program, f) > k:
                passes = False
                break
        if passes:
            if accepted is not None:
                raise ValueError('More than one attachment passed in the injective regime.')
            accepted = candidate
    if accepted is None:
        raise ValueError('No attachment has every input character below the cutoff.')
    if not binary_topology(accepted, labels):
        raise ValueError('The accepted graph is not a binary tree.')
    record['certificate'] = 'binary topology; full input membership; exact cardinality'
    return accepted


def as_newick(graph, labels):
    leaves = set(labels)
    root = next(u for u in sorted(graph) if u not in leaves)
    def visit(u, parent):
        if u in leaves:
            return str(u+1)
        return '('+','.join(sorted(visit(v, u) for v in graph[u] if v != parent))+')'
    return visit(root, None)+';'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alignment', type=Path)
    parser.add_argument('--score', required=True, type=int, dest='k')
    args = parser.parse_args()
    alignment = [line.strip() for line in args.alignment.read_text().splitlines() if line.strip()]
    trace = []
    try:
        graph = reconstruct(alignment, args.k, trace=trace)
    except ValueError as exc:
        parser.error(str(exc))
    labels = tuple(range(len(alignment[0])))
    print(json.dumps(dict(status='recognized', leaves=len(labels), cutoff=args.k,
                         characters=len(alignment), newick=as_newick(graph, labels),
                         edges=[[u+1 if u >= 0 else u, v+1 if v >= 0 else v]
                                for u in sorted(graph) for v in sorted(graph[u]) if u < v],
                         internal_vertices='negative integers', trace=trace,
                         formal_status='mathematical/executable checkpoint; no structural Lean target'),
                     indent=2))


if __name__ == '__main__':
    main()
