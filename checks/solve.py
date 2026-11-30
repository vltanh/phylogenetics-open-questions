#!/usr/bin/env python3
"""Exact completion/reconstruction for quartet tables with linear missing supports.

Input JSON: {"n": 6, "quartets": [{"taxa":[0,1,2,3],"value":0}, ...]}.
Taxa are 0..n-1; a quartet digit is the smallest taxon's partner index minus one.
The algorithm accepts arbitrary data, not a promise of triplewise compatibility.
"""
from itertools import combinations
from collections import deque
from functools import lru_cache
from pathlib import Path
import json,sys,argparse
from trees import data

@lru_cache(None)
def small_rows(k):
    supports,_,_,rows=data(k)
    return supports,rows

def linear_holes(holes):
    seen={}
    for H in holes:
        for pair in combinations(H,2):
            if pair in seen:return False,(seen[pair],H)
            seen[pair]=H
    return True,None

def local_profile(table,S):
    ss,rr=small_rows(len(S))
    mapped=[tuple(S[i] for i in q) for q in ss]
    valid=[r for r in rr if all(q not in table or table[q]==r[j] for j,q in enumerate(mapped))]
    return mapped,valid

def conflict(table,S):
    """Return a literal at-most-three-quartet incompatibility certificate."""
    S=tuple(sorted(S));ss,rr=small_rows(len(S));mapped=[tuple(S[i] for i in q) for q in ss]
    present=[j for j,q in enumerate(mapped) if q in table]
    for size in (1,2,3):
        for J in combinations(present,size):
            if not any(all(r[j]==table[mapped[j]] for j in J) for r in rr):
                return [{'taxa':list(mapped[j]),'value':table[mapped[j]]} for j in J]
    raise AssertionError('Expected a certified local obstruction')

def distances(edges,leaves):
    adj={}
    for a,b in edges:adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a)
    out={}
    for a in leaves:
        dist={a:0};queue=deque([a])
        while queue:
            x=queue.popleft()
            for y in adj[x]:
                if y not in dist:dist[y]=dist[x]+1;queue.append(y)
        for b in leaves:out[a,b]=dist[b]
    return out

def quartet_from_dist(D,S):
    a,b,c,d=S
    sums=(D[a,b]+D[c,d],D[a,c]+D[b,d],D[a,d]+D[b,c])
    value=min(range(3),key=sums.__getitem__)
    assert sum(x==sums[value] for x in sums)==1
    return value

def reconstruct(n,table):
    edges={(0,n),(1,n),(2,n)};next_internal=n+1
    for x in range(3,n):
        chosen=None
        for a,b in sorted(edges):
            candidate=set(edges);candidate.remove((a,b));z=next_internal
            candidate.update({tuple(sorted((a,z))),tuple(sorted((b,z))),tuple(sorted((x,z)))})
            D=distances(candidate,range(x+1))
            if all(quartet_from_dist(D,(*S,x))==table[(*S,x)] for S in combinations(range(x),3)):
                chosen=candidate;break
        if chosen is None:raise AssertionError('Five-consistent complete table failed reconstruction')
        edges=chosen;next_internal+=1
    return sorted(edges)

def newick(edges,n):
    adj={}
    for a,b in edges:adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a)
    root=min(x for x in adj if x>=n)
    def rec(x,parent):
        if x<n:return str(x)
        children=sorted(rec(y,x) for y in adj[x] if y!=parent)
        return '('+','.join(children)+')'
    return rec(root,None)+';'

def solve(n,observed,reconstruct_tree=True):
    if n<5:raise ValueError('This implementation uses the unique-completion theorem for n>=5')
    supports=list(combinations(range(n),4));universe=set(supports)
    for S,v in observed.items():
        if S not in universe or v not in (0,1,2):raise ValueError('Invalid quartet support or digit')
    holes=[S for S in supports if S not in observed]
    linear,witness=linear_holes(holes)
    if not linear:return {'in_class':False,'overlapping_missing_supports':witness}
    full=dict(observed);witnesses={}
    for H in holes:
        x=next(x for x in range(n) if x not in H);S=tuple(sorted((*H,x)))
        mapped,rows=local_profile(observed,S)
        if not rows:
            return {'in_class':True,'compatible':False,'conflict':conflict(observed,S)}
        assert len(rows)==1,'Four of five quartet entries must determine the tree uniquely'
        full[H]=rows[0][mapped.index(H)];witnesses[H]=x
    for S in combinations(range(n),5):
        _,rows=local_profile(full,S)
        if not rows:
            local_holes=[H for H in combinations(S,4) if H in witnesses]
            assert len(local_holes)<=1
            if local_holes:
                H=local_holes[0];S=tuple(sorted(set(S)|{witnesses[H]}))
            return {'in_class':True,'compatible':False,'conflict':conflict(observed,S)}
    out={'in_class':True,'compatible':True,'unique':True,
         'completed_quartets':[{'taxa':list(S),'value':full[S]} for S in supports],
         'filled':[{'taxa':list(H),'value':full[H],'witness':witnesses[H]} for H in holes]}
    if reconstruct_tree:
        edges=reconstruct(n,full);out['edges']=edges;out['newick']=newick(edges,n)
    return out

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('input',type=Path);args=ap.parse_args()
    raw=json.loads(args.input.read_text());observed={}
    for q in raw['quartets']:
        S=tuple(q['taxa'])
        if S in observed:raise ValueError('Repeated quartet support')
        observed[S]=q['value']
    print(json.dumps(solve(raw['n'],observed),indent=2))
if __name__=='__main__':main()
