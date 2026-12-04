#!/usr/bin/env python3
"""Exact consistency-aware fragment-shape scan calibration.

All arithmetic is rational. The scoring statistic is the sum of the primitive
substitution scores over distinct residue comparisons. It is a proposed new
statistic, not an assertion that DIALIGN's nonlinear fragment weights are unchanged.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import defaultdict
import heapq


def compositions(total, slots):
    if slots == 1:
        yield (total,)
    else:
        for head in range(total + 1):
            for tail in compositions(total - head, slots - 1):
                yield (head,) + tail


def poly_add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Q(0)) + v
    return {k: v for k, v in out.items() if v}


def poly_mul(a, b):
    out = defaultdict(Q)
    for i, u in a.items():
        for j, v in b.items():
            out[i+j] += u*v
    return {k: v for k, v in out.items() if v}


@dataclass(frozen=True)
class Fragment:
    left: tuple  # (row, block, first offset)
    right: tuple
    length: int

    def pairs(self):
        for t in range(self.length):
            u = self.left[:2] + (self.left[2]+t,)
            v = self.right[:2] + (self.right[2]+t,)
            yield tuple(sorted((u, v)))


class Shape:
    def __init__(self, lengths, blocks, fragments):
        self.lengths = tuple(lengths)
        self.blocks = tuple(tuple(r) for r in blocks)
        self.fragments = tuple(fragments)
        if len(self.lengths) != len(self.blocks):
            raise ValueError("Provide one block list per physical row")
        if any(type(length) is not int or length < 0 for length in self.lengths):
            raise ValueError("Row lengths must be nonnegative integers")
        if any(type(length) is not int or length <= 0 for row in self.blocks for length in row):
            raise ValueError("Block lengths must be positive integers")
        self.slack = tuple(L-sum(bs) for L, bs in zip(self.lengths, self.blocks))
        if min(self.slack, default=0) < 0:
            raise ValueError("The occupied blocks must fit in their row")
        self.sites = tuple((r,b,t) for r,bs in enumerate(self.blocks)
                           for b,ell in enumerate(bs) for t in range(ell))
        sites = set(self.sites)
        edges = set()
        forced_adjacent = set()
        for f in self.fragments:
            if type(f.length) is not int or f.length <= 0:
                raise ValueError("Fragment lengths must be positive integers")
            for endpoint in (f.left, f.right):
                if len(endpoint) != 3 or any(type(value) is not int for value in endpoint):
                    raise ValueError("An endpoint must be a (row, block, offset) integer triple")
                row, block, start = endpoint
                if endpoint not in sites or (row, block, start + f.length - 1) not in sites:
                    raise ValueError("A fragment must stay within its endpoint blocks")
            if f.left[0] == f.right[0]:
                raise ValueError("A fragment must compare distinct rows")
            edges.update(f.pairs())
            for endpoint in (f.left, f.right):
                r,b,start = endpoint
                for t in range(start, start+f.length-1):
                    forced_adjacent.add((r,b,t))
        # Every row block is exactly a fragment-forced contiguous piece.
        if {v for e in edges for v in e} != sites:
            raise ValueError("Every covered site must belong to a fragment")
        if any((r,b,t) not in forced_adjacent for r,bs in enumerate(self.blocks)
               for b,ell in enumerate(bs) for t in range(ell-1)):
            raise ValueError("Every internal block adjacency must belong to a fragment")
        self.edges = tuple(sorted(edges))
        self.columns = self._consistent_columns()
        self.placement_count = 1
        for L,bs in zip(self.lengths, self.blocks):
            self.placement_count *= comb(L-sum(bs)+len(bs), len(bs))

    def _consistent_columns(self):
        parent = {v:v for v in self.sites}
        def root(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v
        for u,v in self.edges:
            parent[root(u)] = root(v)
        comps = defaultdict(list)
        for v in self.sites:
            comps[root(v)].append(v)
        if any(len({v[0] for v in column}) != len(column) for column in comps.values()):
            raise ValueError("A column contains two sites from one row")
        arcs = {c:set() for c in comps}
        for r in range(len(self.blocks)):
            row = [v for v in self.sites if v[0] == r]
            for u,v in zip(row,row[1:]):
                arcs[root(u)].add(root(v))
        indeg = {c:0 for c in comps}
        for c in arcs:
            for d in arcs[c]: indeg[d] += 1
        queue = [c for c in comps if not indeg[c]]
        heapq.heapify(queue); ordered=[]
        while queue:
            c=heapq.heappop(queue);ordered.append(tuple(sorted(comps[c])))
            for d in sorted(arcs[c]):
                indeg[d] -= 1
                if not indeg[d]: heapq.heappush(queue,d)
        if len(ordered) != len(comps):
            raise ValueError("The fragments impose a row-order cycle")
        return tuple(ordered)

    def placements(self):
        choices = [tuple(compositions(s, len(bs)+1)) for s,bs in zip(self.slack,self.blocks)]
        for gaps in product(*choices):
            placement = {}
            for r,bs in enumerate(self.blocks):
                cursor = 0
                for b,ell in enumerate(bs):
                    cursor += gaps[r][b]
                    for t in range(ell): placement[(r,b,t)] = (r,cursor+t)
                    cursor += ell
                assert cursor + gaps[r][-1] == self.lengths[r]
            yield placement

    def score(self, labels, matrix):
        return sum(matrix[labels[u]][labels[v]] for u,v in self.edges)

    def placement_score(self, sequences, placement, matrix):
        return self.score({v:sequences[r][p] for v,(r,p) in placement.items()},matrix)


def column_distribution(vertices, edges, background, matrix):
    """Polynomial bucket elimination on the actual column comparison graph."""
    q=len(matrix); shift=min(map(min,matrix))
    factors=[]
    for v in vertices:
        factors.append(((v,),{(a,):{0:background[v[0]][a]} for a in range(q)}))
    for u,v in edges:
        factors.append(((u,v),{(a,b):{matrix[a][b]-shift:Q(1)}
                              for a,b in product(range(q),repeat=2)}))
    remaining=set(vertices);width=0
    while remaining:
        def scope_at(v):
            return set().union(*(set(s) for s,_ in factors if v in s))
        v=min(remaining,key=lambda v:(len(scope_at(v)),v))
        bucket=[(s,t) for s,t in factors if v in s]
        factors=[(s,t) for s,t in factors if v not in s]
        scope=tuple(sorted(set().union(*(set(s) for s,_ in bucket))-{v}))
        width=max(width,len(scope))
        table={}
        for state in product(range(q),repeat=len(scope)):
            fixed=dict(zip(scope,state)); acc={}
            for letter in range(q):
                env={**fixed,v:letter}; term={0:Q(1)}
                for s,t in bucket:
                    term=poly_mul(term,t[tuple(env[u] for u in s)])
                acc=poly_add(acc,term)
            table[state]=acc
        factors.append((scope,table));remaining.remove(v)
    out={0:Q(1)}
    for scope,table in factors:
        assert not scope
        out=poly_mul(out,table[()])
    assert sum(out.values(),Q(0))==1
    return out,width


def distribution(shape, background, matrix):
    q=len(matrix)
    if q == 0 or any(len(row) != q or any(type(score) is not int for score in row)
                     for row in matrix):
        raise ValueError("Provide a nonempty square matrix of integer scores")
    if len(background) != len(shape.lengths) or any(
        len(row) != q or sum(row, Q(0)) != 1 or min(row) < 0 for row in background
    ):
        raise ValueError("Provide one normalized nonnegative alphabet background per row")
    out={0:Q(1)};width=0
    for column in shape.columns:
        C=set(column); edges=[e for e in shape.edges if e[0] in C]
        assert all(v in C for _,v in edges)
        p,w=column_distribution(column,edges,background,matrix)
        out=poly_mul(out,p);width=max(width,w)
    shift=len(shape.edges)*min(map(min,matrix))
    return {s+shift:p for s,p in out.items()},width


def exact_tail(dist, threshold):
    return sum((p for s,p in dist.items() if s>=threshold),Q(0))


def adjusted_bound(shape, dist, observed_score, prior=Q(1)):
    if not 0 < prior <= 1:
        raise ValueError("A shape's catalogue prior must lie in (0, 1]")
    return min(Q(1),shape.placement_count*exact_tail(dist,observed_score)/prior)


def brute_distribution(shape, background, matrix):
    q=len(matrix); out=defaultdict(Q)
    for a in product(range(q),repeat=len(shape.sites)):
        labels=dict(zip(shape.sites,a));mass=Q(1)
        for v in shape.sites: mass*=background[v[0]][labels[v]]
        out[shape.score(labels,matrix)]+=mass
    return {s:p for s,p in out.items() if p}


def full_samples(lengths, background):
    q=len(background[0]); sites=[(r,t) for r,L in enumerate(lengths) for t in range(L)]
    for a in product(range(q),repeat=len(sites)):
        seqs=[[0]*L for L in lengths];mass=Q(1)
        for (r,t),letter in zip(sites,a):
            seqs[r][t]=letter;mass*=background[r][letter]
        yield tuple(map(tuple,seqs)),mass
