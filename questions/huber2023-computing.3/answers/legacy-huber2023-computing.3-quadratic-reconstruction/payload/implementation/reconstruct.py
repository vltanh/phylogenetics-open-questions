#!/usr/bin/env python3
"""Deterministic quadratic reconstruction on promised NC1--NC5 inputs.

Each input pair is (S,H), two equal-length strings of '0' and '1'. The i-th
character denotes taxon i. Vertices retain their input indices. No NC validity
test is run: the source consensus algorithm already guarantees this promise.
Shape checks take O(Mn); invalid compatible-set promises have no guaranteed
output. Use checks/verify.py for the separate expensive diagnostic oracle.
"""
import argparse
import json
from dataclasses import dataclass


@dataclass
class Network:
    pairs: list
    edges: list
    hasse_edges: list
    strict_parent: list
    root: int
    leaf_vertices: list
    pointer_writes: int


class BitTrie:
    """Array-backed binary trie: no hashing of taxon sets."""
    def __init__(self):
        self.children = [[-1, -1]]
        self.values = [None]

    def node(self, bits, create=False):
        u = 0
        for bit in bits:
            b = bit == '1'
            v = self.children[u][b]
            if v == -1:
                if not create:
                    return None
                v = len(self.children)
                self.children[u][b] = v
                self.children.append([-1, -1])
                self.values.append(None)
            u = v
        return u


def reconstruct(pairs):
    """Return the source canonical network in O(Mn+M+n) word-RAM time.

    Preconditions: distinct pairs satisfying source NC1--NC5; n >= 1.
    Byte-string indexing and integer vertex/pointer operations cost O(1).
    Memory is O(Mn+M+n); the output has at most 2M arcs.
    """
    pairs = [(s, h) for s, h in pairs]
    if not pairs or not pairs[0][0]:
        raise ValueError('a nonempty compatible input on at least one taxon is required')
    n = len(pairs[0][0]); m = len(pairs)
    sizes = []
    for s, h in pairs:
        if len(s) != n or len(h) != n or any(c not in '01' for c in s+h):
            raise ValueError('S and H must be length-n binary strings')
        ns, nh = s.count('1'), h.count('1')
        if not ns or any(a == b == '1' for a, b in zip(s, h)):
            raise ValueError('S must be nonempty and disjoint from H')
        sizes.append((ns, nh))
    order = list(range(m))
    for key in (1, 0):
        buckets = [[] for _ in range(n+1)]
        for p in order:
            buckets[sizes[p][key]].append(p)
        order = [p for bucket in reversed(buckets) for p in bucket]
    last = [None]*n
    parent = [None]*m
    writes = 0
    for p in order:
        s = pairs[p][0]
        x = s.index('1')
        parent[p] = last[x]
        for y, bit in enumerate(s):
            if bit == '1':
                last[y] = p
                writes += 1
    nonminimal = [False]*m
    for p, q in enumerate(parent):
        if sizes[p][1] and q is not None and pairs[p][1] == pairs[q][1]:
            nonminimal[q] = True
    fibres = BitTrie()
    for p, (_, h) in enumerate(pairs):
        if sizes[p][1] and not nonminimal[p]:
            k = fibres.node(h, create=True)
            if fibres.values[k] is None:
                fibres.values[k] = []
            fibres.values[k].append(p)
    edges = []; hasse = []
    root = None; leaves = [None]*n
    for v, (s, h) in enumerate(pairs):
        mins = []
        if sizes[v][1] == 0:
            k = fibres.node(s)
            if k is not None:
                mins = fibres.values[k] or []
            if sizes[v][0] == n:
                root = v
            if sizes[v][0] == 1:
                leaves[s.index('1')] = v
        if len(mins) > 2:
            raise ValueError('input violates the NC1--NC5 promise')
        for p in mins:
            hasse.append((p, v))
            edges.append((p, v))
        if parent[v] is not None and len(mins) <= 1:
            edges.append((parent[v], v))
            if not mins:
                hasse.append((parent[v], v))
    return Network(pairs, edges, hasse, parent, root, leaves, writes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON file containing {"pairs": [[S,H], ...]}')
    args = parser.parse_args()
    with open(args.input) as stream:
        data = json.load(stream)
    result = reconstruct(data['pairs'])
    print(json.dumps(result.__dict__, indent=2))
