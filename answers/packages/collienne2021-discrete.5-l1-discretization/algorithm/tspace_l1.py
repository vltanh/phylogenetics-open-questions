#!/usr/bin/env python3
"""Exact intrinsic L1 distance and Euclidean certificates on raw time trees.

Leaves are 0,...,n-1; a branch is (nonnegative rational time,left,right).
Equal heights and zero internal edges are allowed. Floats are rejected to keep
all values and certificates exact. The topology protocol follows FindPath;
the array implementation is adapted from the companion compressed-DCT package.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Move:
    kind: str
    args: tuple


class TreeState:
    def __init__(self, tree):
        pending, leaves = [tree], []
        while pending:
            t = pending.pop()
            if isinstance(t, int):
                leaves.append(t)
            else:
                if not isinstance(t, tuple) or len(t) != 3:
                    raise ValueError('Use (time,left,right) branches')
                pending.extend(t[1:])
        self.n = len(leaves)
        if self.n < 2 or sorted(leaves) != list(range(self.n)):
            raise ValueError('Use each label 0,...,n-1 once, n>=2')
        self.time = [Fraction(0)] * self.n
        self.children = [[] for _ in leaves]
        self.parent = [-1] * self.n
        pending, built = [(tree, False)], {}
        while pending:
            t, done = pending.pop()
            if isinstance(t, int):
                continue
            if not done:
                pending.extend(((t, True), (t[2], False), (t[1], False)))
                continue
            a = t[1] if isinstance(t[1], int) else built[id(t[1])]
            b = t[2] if isinstance(t[2], int) else built[id(t[2])]
            if isinstance(t[0], (float, bool)):
                raise ValueError('Use exact rational times, not floating point')
            h = Fraction(t[0])
            if h < max(self.time[a], self.time[b]):
                raise ValueError('A parent cannot be younger than its children')
            v = len(self.time)
            self.time.append(h); self.children.append([a,b]); self.parent.append(-1)
            self.parent[a] = self.parent[b] = v
            built[id(t)] = v
        self.root = built[id(tree)]
        # Postorder IDs break ties by a linear extension of ancestry.
        self.order = sorted(range(self.n, 2*self.n-1), key=lambda v: (self.time[v],v))
        self.pos = [0]*(2*self.n-1)
        for j,v in enumerate(self.order): self.pos[v] = j

    def nested(self):
        out = list(range(self.n)) + [None]*(self.n-1)
        for v in self.order:
            a,b=self.children[v];out[v]=(self.time[v],out[a],out[b])
        return out[self.root]

    def key(self, contracted=False):
        masks = [1<<v for v in range(self.n)]+[0]*(self.n-1)
        for v in self.order:
            a,b=self.children[v];masks[v]=masks[a]|masks[b]
        return tuple(sorted((masks[v],self.time[v]) for v in self.order
            if not contracted or self.parent[v] == -1
            or self.time[v] < self.time[self.parent[v]]))

    def clocks(self):
        return tuple(self.time[v] for v in self.order)

    def validate(self, unit):
        for j,v in enumerate(self.order):
            assert self.time[v] >= 0
            if j: assert self.time[v] >= self.time[self.order[j-1]]+unit
            for c in self.children[v]:
                assert self.parent[c] == v and self.time[c] <= self.time[v]
                if c >= self.n: assert self.pos[c] < j

    def apply(self, move, unit=Fraction(0), check=False):
        if move.kind == 'length':
            v,new = move.args
            old=self.time[v];self.time[v]=new;cost=abs(new-old)
        elif move.kind == 'rank':
            u,v=move.args
            assert abs(self.pos[u]-self.pos[v]) == 1
            assert abs(self.time[u]-self.time[v]) == unit
            assert self.parent[u] != v and self.parent[v] != u
            self.time[u],self.time[v]=self.time[v],self.time[u]
            i,j=self.pos[u],self.pos[v]
            self.order[i],self.order[j]=self.order[j],self.order[i]
            self.pos[u],self.pos[v]=j,i;cost=unit
        elif move.kind == 'nni':
            u,v,z,w=move.args
            assert self.pos[u] == self.pos[v]+1
            assert self.parent[v] == u and self.time[u] == self.time[v]+unit
            assert z in self.children[v] and w in self.children[u] and w != v
            self.children[v][self.children[v].index(z)]=w
            self.children[u][self.children[u].index(w)]=z
            self.parent[z]=u;self.parent[w]=v;cost=unit
        else:
            raise ValueError('Unknown move')
        if check:self.validate(unit)
        return cost


@dataclass
class Result:
    distance: Fraction
    crossings: int
    moves: list[Move]


def solve(source, target, *, unit=Fraction(0), witness=False, check=False):
    """O(n^2) exact arithmetic operations; default unit=0 is intrinsic L1.

    unit=1 on integer DCT inputs is supplied for direct decomposition checks.
    Diagnostic check=True is not included in the stated operation count.
    """
    unit=Fraction(unit)
    if unit < 0:raise ValueError('unit must be nonnegative')
    cur,dest=TreeState(source),TreeState(target)
    if cur.n != dest.n:raise ValueError('Taxon sets differ')
    cur.validate(unit);dest.validate(unit)
    if unit:
        for state in (cur,dest):
            if state.time[state.order[0]] < unit or any(
                    (state.time[v]/unit).denominator != 1 for v in state.order):
                raise ValueError('Positive unit requires positive integral grid coordinates')
    n=cur.n;cost=Fraction(0);crossings=0;moves=[]
    reps=list(range(n))+[0]*(n-1)
    for v in dest.order:reps[v]=reps[dest.children[v][0]]

    def perform(move):
        nonlocal cost,crossings
        cost += cur.apply(move,unit,check)
        crossings += move.kind != 'length'
        if witness:moves.append(move)

    for i,dest_v in enumerate(dest.order):
        r=dest.time[dest_v]
        for j in range(n-2,i-1,-1):
            v=cur.order[j];new=max(cur.time[v],r+(j-i)*unit)
            if new != cur.time[v]:perform(Move('length',(v,new)))
        a,b=(reps[c] for c in dest.children[dest_v])
        color=[0]*(2*n-1);color[a]=1;color[b]=2;u=-1
        for v in cur.order:
            x,y=cur.children[v];color[v]=color[x]|color[y]
            if color[v] == 3 and u == -1:u=v
        assert u != -1
        while cur.pos[u] > i:
            j=cur.pos[u];v=cur.order[j-1];new=cur.time[v]+unit
            if cur.time[u] != new:perform(Move('length',(u,new)))
            if cur.parent[v] != u:
                perform(Move('rank',(u,v)))
            else:
                x,y=cur.children[v]
                assert (color[x] == 0) != (color[y] == 0)
                z=x if color[x] == 0 else y
                w=next(c for c in cur.children[u] if c != v)
                perform(Move('nni',(u,v,z,w)))
                color[v]=color[cur.children[v][0]]|color[cur.children[v][1]]
                color[u]=color[cur.children[u][0]]|color[cur.children[u][1]]
                u=v
        if cur.time[u] != r:perform(Move('length',(u,r)))
    if check:assert cur.key() == dest.key()
    assert crossings <= (n-1)*(n-2)//2
    return Result(cost,crossings,moves)


def transform(tree, f):
    """Apply f(zero-based occupied rank,time), retaining the ranked refinement."""
    t=TreeState(tree)
    for j,v in enumerate(t.order):t.time[v]=f(j,t.time[v])
    return t.nested()


def round_grid(tree, delta):
    delta=Fraction(delta)
    if delta <= 0:raise ValueError('delta must be positive')
    return transform(tree,lambda j,h:int(h//delta)+j+1)


def floor_times(tree, delta):
    delta=Fraction(delta)
    if delta <= 0:raise ValueError('delta must be positive')
    return transform(tree,lambda j,h:delta*(h//delta))


def rank_slack(tree, unit=1):
    return transform(tree,lambda j,h:h-j*unit)


def euclidean_certificate(source, target):
    """Exact bounds represented by rational squared segment lengths.

    If result.distance = L and N=n-1, then L/sqrt(N) <= d2.
    The upper bound is sum(sqrt(q) for q in squared_segments). It is the
    explicit chord-shortened L1 path, is at most L, and needs no numeric solver.
    """
    result=solve(source,target,witness=True)
    cur=TreeState(source);origins={};square=Fraction(0);squared=[]
    for move in result.moves:
        if move.kind != 'length':
            squared.append(square);square=Fraction(0);origins.clear()
            cur.apply(move)
        else:
            v,new=move.args
            old=cur.time[v];origin=origins.setdefault(v,old)
            square+=(new-origin)**2-(old-origin)**2
            cur.apply(move)
    squared.append(square)
    return {'l1_distance':result.distance,'dimension':cur.n-1,
            'squared_segments':tuple(q for q in squared if q),
            'crossings':result.crossings,'moves':result.moves}


if __name__ == '__main__':
    t=(4,(1,0,1),2);r=(5,0,(Fraction(3,2),1,2))
    result=solve(t,r,witness=True,check=True)
    print({'l1_distance':str(result.distance),'crossings':result.crossings,
           'move_blocks':len(result.moves)})
