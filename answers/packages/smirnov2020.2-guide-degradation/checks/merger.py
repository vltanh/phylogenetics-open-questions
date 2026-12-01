#!/usr/bin/env python3
"""Exact attachment diagnostics for two unrooted constraint trees.

Only the Python standard library is needed. Graph operations and breadth-first
edge distances are separate from the finite split-coordinate implementation.
Run `python merger.py --example 5 7` for a sharp 12-leaf witness, or pass
`--truth truth.nwk --estimate estimate.nwk --left A1,A2,A3`.
"""
from __future__ import annotations
import argparse
from collections import deque
from dataclasses import dataclass
import json
from pathlib import Path
import re


@dataclass
class Tree:
    adj: dict[int, set[int]]
    labels: dict[int, str]

    def copy(self):
        return Tree({u: set(v) for u, v in self.adj.items()}, dict(self.labels))

    def edges(self):
        return sorted((u, v) for u, vs in self.adj.items() for v in vs if u < v)

    def taxa(self):
        return frozenset(self.labels.values())

    def validate(self, binary=False):
        assert self.adj and len(self.edges()) == len(self.adj)-1
        assert len(set(self.labels.values())) == len(self.labels)
        start = next(iter(self.adj))
        seen, queue = {start}, [start]
        for u in queue:
            for v in self.adj[u]:
                assert u in self.adj[v]
                if v not in seen:
                    seen.add(v); queue.append(v)
        assert len(seen) == len(self.adj)
        for u, vs in self.adj.items():
            assert (len(vs) == 1) == (u in self.labels)
            if u not in self.labels:
                assert len(vs) == 3 if binary else len(vs) >= 3

    def side(self, edge, endpoint=None):
        u, v = edge
        if endpoint is not None:
            u, v = (u, v) if u == endpoint else (v, u)
        seen, todo = {u}, [u]
        for x in todo:
            for y in self.adj[x]:
                if {x, y} == {u, v}:
                    continue
                if y not in seen:
                    seen.add(y); todo.append(y)
        return frozenset(self.labels[x] for x in seen if x in self.labels)

    def splits(self, nontrivial=False):
        taxa = self.taxa(); anchor = min(taxa)
        out = set()
        for edge in self.edges():
            s = self.side(edge)
            if anchor in s:
                s = taxa-s
            if not nontrivial or 1 < len(s) < len(taxa)-1:
                out.add(s)
        return frozenset(out)

    def canonical_edges(self):
        taxa = self.taxa(); anchor = min(taxa)
        out = {}
        for edge in self.edges():
            s = self.side(edge)
            if anchor in s:
                s = taxa-s
            out[s] = edge
        return out

    def newick(self):
        root = min(u for u in self.adj if u not in self.labels)
        def walk(u, p):
            if u in self.labels:
                return self.labels[u]
            pieces = [walk(v, u) for v in self.adj[u] if v != p]
            return '('+','.join(sorted(pieces))+')'
        return walk(root, None)+';'


def add_edge(tree, u, v):
    tree.adj.setdefault(u, set()).add(v)
    tree.adj.setdefault(v, set()).add(u)


def subdivide(tree, edge):
    u, v = edge; w = max(tree.adj)+1
    tree.adj[u].remove(v); tree.adj[v].remove(u)
    add_edge(tree, u, w); add_edge(tree, w, v)
    return w


def join(left, right, e, f):
    assert left.taxa().isdisjoint(right.taxa())
    out = left.copy()
    offset = max(out.adj)+1
    mapping = {u: i+offset for i, u in enumerate(sorted(right.adj))}
    for u, vs in right.adj.items():
        out.adj[mapping[u]] = {mapping[v] for v in vs}
    out.labels.update({mapping[u]: x for u, x in right.labels.items()})
    x = subdivide(out, e)
    y = subdivide(out, (mapping[f[0]], mapping[f[1]]))
    add_edge(out, x, y)
    return out


def edge_distances(tree, source):
    edges = tree.edges()
    incident = {u: [] for u in tree.adj}
    for e in edges:
        for u in e:
            incident[u].append(e)
    dist, queue = {source: 0}, deque([source])
    while queue:
        e = queue.popleft()
        for u in e:
            for f in incident[u]:
                if f not in dist:
                    dist[f] = dist[e]+1
                    queue.append(f)
    return dist


def root_sides(taxa, edges, root):
    ancestors = {e for e in edges if root < e}
    return frozenset((set(edges)-ancestors) |
                     {taxa-e for e in ancestors | {root}})


def ancestor_distance(edges, e, f):
    ae = {c for c in edges if e < c}
    af = {c for c in edges if f < c}
    return len(ae-af)+len(af-ae)+(0 if e <= f or f <= e else 1)


def predicted_splits(left, right, e, f):
    A, B = left.taxa(), right.taxa(); all_taxa = A | B
    sides = root_sides(A, left.splits(), e) | root_sides(B, right.splits(), f) | {A}
    anchor = min(all_taxa)
    return frozenset(all_taxa-s if anchor in s else s for s in sides)


def restriction(tree, taxa):
    out = tree.copy()
    for u in list(out.labels):
        if out.labels[u] not in taxa:
            del out.labels[u]
    changed = True
    while changed:
        changed = False
        for u in list(out.adj):
            if u in out.labels or u not in out.adj:
                continue
            ns = list(out.adj[u])
            if len(ns) <= 1:
                for v in ns:
                    out.adj[v].remove(u)
                del out.adj[u]; changed = True
            elif len(ns) == 2:
                v, w = ns
                out.adj[v].remove(u); out.adj[w].remove(u)
                del out.adj[u]; add_edge(out, v, w); changed = True
    out.validate()
    return out


def attachment_edge(full, local):
    taxa, all_taxa = local.taxa(), full.taxa()
    sides = set()
    for edge in full.edges():
        s = full.side(edge)
        for c in (s, all_taxa-s):
            if c and c < taxa:
                sides.add(c)
    matches = [e for c, e in local.canonical_edges().items()
               if c in sides and taxa-c in sides]
    if len(matches) != 1:
        raise ValueError('The supplied partition does not describe a two-block unblended merger.')
    return matches[0]


def caterpillar(n, prefix='A'):
    if n < 3:
        raise ValueError('Every block needs at least three leaves.')
    m = n-2
    out = Tree({i: set() for i in range(n+m)}, {i: f'{prefix}{i}' for i in range(n)})
    if m == 1:
        for i in range(n): add_edge(out, i, n)
    else:
        for i in range(m-1): add_edge(out, n+i, n+i+1)
        add_edge(out, 0, n); add_edge(out, 1, n)
        for i in range(1, m-1): add_edge(out, i+1, n+i)
        add_edge(out, n-2, n+m-1); add_edge(out, n-1, n+m-1)
    out.validate(binary=True)
    return out


def pendant(tree, label):
    u = next(u for u, x in tree.labels.items() if x == label)
    return tuple(sorted((u, next(iter(tree.adj[u])))))


def parse_newick(text):
    tokens = re.findall(r"\(|\)|,|;|:[^,();]+|[^\s(),;:]+", text.strip())
    tree, idx, nxt = Tree({}, {}), 0, 0
    def node():
        nonlocal idx, nxt
        u = nxt; nxt += 1; tree.adj[u] = set()
        if tokens[idx] == '(':
            idx += 1
            while True:
                v = node(); add_edge(tree, u, v)
                if tokens[idx] == ',': idx += 1; continue
                if tokens[idx] != ')': raise ValueError('Malformed Newick tree.')
                idx += 1; break
            if idx < len(tokens) and tokens[idx] not in (',', ')', ';') and not tokens[idx].startswith(':'):
                idx += 1  # internal label
        else:
            tree.labels[u] = tokens[idx]; idx += 1
        if idx < len(tokens) and tokens[idx].startswith(':'): idx += 1
        return u
    root = node()
    if tokens[idx:] not in ([], [';']): raise ValueError('Trailing Newick content.')
    if len(tree.adj[root]) == 2:
        u, v = tree.adj[root]
        tree.adj[u].remove(root); tree.adj[v].remove(root)
        del tree.adj[root]; add_edge(tree, u, v)
    tree.validate()
    return tree


def analyze(truth, estimate, left_taxa):
    assert truth.taxa() == estimate.taxa()
    A = frozenset(left_taxa); B = truth.taxa()-A
    if min(len(A), len(B)) < 3:
        raise ValueError('Each block must have at least three taxa.')
    bridge = B if min(truth.taxa()) in A else A
    if bridge not in truth.splits() or bridge not in estimate.splits():
        raise ValueError('Both trees must contain the specified two-block bridge.')
    left, right = restriction(truth, A), restriction(truth, B)
    if restriction(estimate, A).splits() != left.splits() or restriction(estimate, B).splits() != right.splits():
        raise ValueError('The two global trees do not have the same constraint trees.')
    ea, eb = attachment_edge(truth, left), attachment_edge(truth, right)
    fa, fb = attachment_edge(estimate, left), attachment_edge(estimate, right)
    da, db = edge_distances(left, ea)[fa], edge_distances(right, eb)[fb]
    fn = len(truth.splits()-estimate.splits())
    assert fn == da+db
    diam_a = max(max(edge_distances(left, e).values()) for e in left.edges())
    diam_b = max(max(edge_distances(right, e).values()) for e in right.edges())
    nt = len(truth.splits(nontrivial=True))
    return {'taxa': len(truth.taxa()), 'block_sizes': [len(A), len(B)],
            'attachment_distances': [da, db], 'FN': fn,
            'RF': len(truth.splits() ^ estimate.splits()),
            'normalized_FN': fn/nt if nt else 0,
            'maximum_FN_for_these_constraints': diam_a+diam_b,
            'number_of_distinct_unblended_mergers': len(left.edges())*len(right.edges())}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--example', nargs=2, type=int, metavar=('LEFT_SIZE','RIGHT_SIZE'))
    p.add_argument('--truth'); p.add_argument('--estimate'); p.add_argument('--left')
    args = p.parse_args()
    if args.example:
        a, b = args.example
        A, B = caterpillar(a, 'A'), caterpillar(b, 'B')
        truth = join(A, B, pendant(A,'A0'), pendant(B,'B0'))
        estimate = join(A, B, pendant(A,f'A{a-1}'), pendant(B,f'B{b-1}'))
        result = analyze(truth, estimate, A.taxa())
        result.update(truth_newick=truth.newick(), guide_newick=estimate.newick())
    elif args.truth and args.estimate and args.left:
        truth = parse_newick(Path(args.truth).read_text())
        estimate = parse_newick(Path(args.estimate).read_text())
        result = analyze(truth, estimate, args.left.split(','))
    else:
        p.error('Use --example A B, or --truth FILE --estimate FILE --left TAXA.')
    print(json.dumps(result, indent=2))


if __name__ == '__main__': main()
