#!/usr/bin/env python3
"""Exact Purvis MRP check, independent multifurcating-tree enumeration, and certificate regeneration."""
from __future__ import annotations
from functools import lru_cache
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
import argparse, json, math

from kernel_blocks import synchronize

ROOT = Path(__file__).resolve().parents[1]
FULL = 63
# Integers are leaves; tuples (of any arity >=2) are literal rooted vertices.
INPUTS = (( (0,((1,3),5)),(2,4)), ((((0,(1,4)),3),2),5), ((((0,1),5),3),(2,4)))
TARGET_TREE = (((0,(1,(2,4))),3),5)
RIVAL_TREE = (((0,(1,(2,4))),5),3)
TARGET = frozenset((20,22,23,31))
RAYS = ((-2,3,0),(0,3,-2),(1,1,-1),(2,-1,2),(1,0,0),(0,1,0),(0,0,1))

@lru_cache(None)
def leaves(t):
    return 1<<t if isinstance(t,int) else sum(leaves(x) for x in t)

def clusters(t):
    if isinstance(t,int): return frozenset()
    return frozenset([leaves(t)] if leaves(t)!=FULL else []) | frozenset().union(*(clusters(x) for x in t))

def newick(t):
    return str(t) if isinstance(t,int) else '('+','.join(map(newick,t))+')'

def purvis(t):
    if isinstance(t,int): return ()
    assert len(t)==2
    a,b=t
    return purvis(a)+purvis(b)+tuple((leaves(c),leaves(d)) for c,d in ((a,b),(b,a)) if not isinstance(c,int))

COLUMNS=tuple(purvis(t) for t in INPUTS)

def parts(mask):
    """Each set partition once, by placement of the least element."""
    if not mask:
        yield ()
        return
    a=mask&-mask
    for p in parts(mask^a):
        yield (a,)+p
        for i in range(len(p)):
            yield p[:i]+(a|p[i],)+p[i+1:]

@lru_cache(None)
def all_trees(mask):
    if mask&(mask-1)==0: return (mask.bit_length()-1,)
    out=[]
    for p in parts(mask):
        if len(p)<2: continue
        for kids in product(*(all_trees(b) for b in p)):
            out.append(tuple(sorted(kids,key=lambda t:leaves(t))))
    return tuple(out)

@lru_cache(None)
def families(mask):
    """Independent split/retain recurrence used only to produce the finite cover."""
    if not mask: return ()
    if mask&(mask-1)==0: return (frozenset(),)
    out=set()
    sub=(mask-1)&mask
    while sub:
        if sub&(mask&-mask):
            for a in families(sub):
                for b in families(mask^sub):
                    out.add(a|b)
                    if mask!=FULL: out.add(a|b|{mask})
        sub=(sub-1)&mask
    return tuple(sorted(out,key=lambda h:tuple(sorted(h))))

def parent(h,a):
    return min(b for b in h|{FULL} if a!=b and a&b==a)

def assignment_cost(h,col,ones):
    """Literal graph-edge changes, minimizing each missing terminal separately."""
    c=int(FULL in ones) # common outgroup R has state 0
    for a in h:
        c+=int((a in ones)!=(parent(h,a) in ones))
    for x in range(6):
        p=parent(h,1<<x)
        if col[0]>>x&1: c+=int(p not in ones)
        elif col[1]>>x&1: c+=int(p in ones)
    return c

def assignment_parsimony(h,col):
    vs=tuple(sorted(h|{FULL}))
    return min(assignment_cost(h,col,frozenset(v for i,v in enumerate(vs) if bits>>i&1))
               for bits in range(1<<len(vs)))

def sankoff(t,col):
    """Independent postorder 2-state DP on raw vertices, no cluster-parent use."""
    if isinstance(t,int):
        return (100,0) if col[0]>>t&1 else ((0,100) if col[1]>>t&1 else (0,0))
    v=[sankoff(c,col) for c in t]
    return tuple(sum(min(a[s],a[1-s]+1) for a in v) for s in (0,1))

def tree_parsimony(t,col):
    a,b=sankoff(t,col)
    return min(a,b+1)

def cost_vector(h):
    return tuple(sum(assignment_parsimony(h,col) for col in cols) for cols in COLUMNS)

def triple(h,a,b,c):
    return any(s>>a&1 and s>>b&1 and not(s>>c&1) for s in h)

def solve3(cols,v):
    """Tiny exact Gaussian elimination for a potential three-ray cone basis."""
    A=[[Fraction(cols[j][i]) for j in range(3)]+[Fraction(v[i])] for i in range(3)]
    for j in range(3):
        i=next((i for i in range(j,3) if A[i][j]),None)
        if i is None: return None
        A[j],A[i]=A[i],A[j]
        z=A[j][j];A[j]=[x/z for x in A[j]]
        for i in range(3):
            if i!=j:
                z=A[i][j];A[i]=[x-z*y for x,y in zip(A[i],A[j])]
    return tuple(A[i][3] for i in range(3))

@lru_cache(None)
def conecert(v):
    if v==(0,0,0): return (1,)+(0,)*7
    for inds in combinations(range(7),3):
        sol=solve3([RAYS[i] for i in inds],v)
        if sol is not None and min(sol)>=0:
            den=math.lcm(*(x.denominator for x in sol)); cs=[0]*7
            for i,x in zip(inds,sol): cs[i]=int(den*x)
            assert sum(cs)>0
            assert all(den*v[j]==sum(cs[i]*RAYS[i][j] for i in range(7)) for j in range(3))
            return (den,)+tuple(cs)
    raise AssertionError(('no conic certificate',v))

def lean_family(h):
    return '{'+', '.join(map(str,sorted(h)))+'}' if h else '∅'

def lean_index(values, depth=2):
    if not values:
        return ".empty"
    if len(values) == 1:
        return f".leaf {lean_family(values[0])}"
    middle = len(values) // 2
    indent = "  " * depth
    left = lean_index(values[:middle], depth + 1)
    right = lean_index(values[middle:], depth + 1)
    return f".branch\n{indent}({left})\n{indent}({right})"

def emit_data(vectors):
    lines = ["import PurvisConsensus.Defs", "",
             "-- Generated by checks/verify.py --write. No score or completeness fact is assumed.",
             "namespace PurvisConsensus", "",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
             "def familyIndex (A : Mask) : FamilyIndex :=",
             "  match A.val with"]
    for mask in range(64):
        lines.append(f"  | {mask} => {lean_index(families(mask), depth=3)}")
    lines += ["  | _ => .empty", "",
              "def familyTable (A : Mask) : List Family := (familyIndex A).entries", "",
              "def certificate (x y z : Nat) : ConeCert :=",
              "  match x, y, z with"]
    for v in sorted(set(vectors)):
        c=conecert(tuple(v[i]-(6,5,6)[i] for i in range(3)))
        lines.append('  | '+', '.join(map(str,v))+' => ⟨'+', '.join(map(str,c))+'⟩')
    lines+=['  | _, _, _ => ⟨0,0,0,0,0,0,0,0⟩','','end PurvisConsensus','']
    return '\n'.join(lines)

def verify(write=False):
    ts=all_trees(FULL)
    hs=families(FULL)
    assert len(ts)==len(hs)==2752
    assert len(set(map(clusters,ts)))==2752
    assert set(map(clusters,ts))==set(hs)
    assert clusters(TARGET_TREE)==TARGET
    assert all(triple(clusters(t),0,1,2) for t in INPUTS)
    assert triple(TARGET,1,2,0)
    assert all(not triple(clusters(t),1,2,0) for t in INPUTS)
    assert cost_vector(clusters((2,(3,((0,(1,4)),5)))))==(8,5,6)
    # Structural closure includes every contraction and both child orders.
    join_count=0
    for a in range(64):
        for b in range(64):
            if a&b: continue
            for h in families(a):
                for k in families(b):
                    assert h|k in families(a|b)
                    if a|b not in (0,1,2,4,8,16,32,63):
                        assert h|k|{a|b} in families(a|b)
                    join_count+=1
    vec={h:cost_vector(h) for h in hs}
    comparisons=0
    for t in ts:
        h=clusters(t)
        for cols in COLUMNS:
            for c in cols:
                assert assignment_parsimony(h,c)==tree_parsimony(t,c)
                comparisons+=1
    base=vec[TARGET]
    assert base==(6,5,6)
    assert all(sum(v)>=18 for h,v in vec.items() if h!=TARGET)
    assert min(sum(v) for h,v in vec.items() if h!=TARGET)==18
    for h,v in vec.items():
        cert=conecert(tuple(v[i]-base[i] for i in range(3)))
        assert cert[0]>0
        assert h==TARGET or sum(cert[1:6])>0
    for t,r in zip((*INPUTS[:1],INPUTS[2],RIVAL_TREE,INPUTS[1]),RAYS[:4]):
        assert tuple(vec[clusters(t)][i]-base[i] for i in range(3))==r
    # Integral replicated profiles and the exact central-tree phase interval.
    weight_cases=0
    for a,b,c in product(range(0,11),repeat=3):
        f=tuple(a*x+b*y+c*z for x,y,z in RAYS[:4])
        ds=[a*(v[0]-6)+b*(v[1]-5)+c*(v[2]-6) for h,v in vec.items() if h!=TARGET]
        assert (min(ds)>=0)==(min(f)>=0)
        assert (min(ds)>0)==(a>0 and min(f)>0)
        weight_cases+=1
    report={'rooted_topologies_including_multifurcations':len(ts),'binary_topologies':sum(len(clusters(t))==4 for t in ts),
            'independent_character_comparisons':comparisons,'disjoint_joins':join_count,
            'distinct_cost_vectors':len(set(vec.values())),'nonnegative_integer_weight_profiles':weight_cases,
            'inputs':[newick(t) for t in INPUTS],'winner':newick(TARGET_TREE),'cost_vector':list(base),
            'optimum':17,'next_score':18,'column_masks':COLUMNS,'all_checks':'PASS','lean':'not compiled'}
    data=emit_data(vec.values())
    dest=ROOT/'lean/PurvisConsensus/Data.lean'
    if write:
        dest.write_text(data)
        (ROOT/'checks/report.json').write_text(json.dumps(report,indent=2)+'\n')
    else:
        assert dest.read_text()==data,'Data.lean differs; regenerate with --write'
    synchronize(families, check=not write)
    print(json.dumps(report,indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');verify(p.parse_args().write)
