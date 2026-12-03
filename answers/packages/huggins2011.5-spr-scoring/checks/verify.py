"""Compare streaming SPR scores to rebuilding moves, and verify a strict NNI trap."""
import sys
from pathlib import Path
from itertools import combinations
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from spr import add_leaf, all_moves, apply, descend, distances, edges, link, score

def trees(n):
    start = {}
    for i in range(3):
        link(start, i, n)
    result = [start]
    for k in range(3,n):
        result = [add_leaf(t,k,n+k-2,e) for t in result for e in sorted(edges(t))]
    return result

def verify():
    rng=Random(45)
    moves=0
    for n in range(4,8):
        all_t=trees(n)
        for T in (all_t if n<=6 else rng.sample(all_t,12)):
            profile=[distances(U,n) for U in rng.sample(all_t,3)]
            A={ij:sum(k*D[ij] for k,D in enumerate(profile,start=1)) for ij in profile[0]}
            W=6
            nni=set()
            for m,v,is_nni,same in all_moves(T,n,W,A):
                U=apply(T,m)
                assert v==score(U,n,W,A)
                if is_nni: nni.add(tuple(sorted(distances(U,n).items())))
                if same: assert distances(U,n)==distances(T,n)
                moves+=1
            assert len(nni)==2*(n-3)
    print("explicitly rebuilt and checked",moves,"moves")

def witness():
    import json
    fixture=json.loads(Path(__file__).with_name("witness.json").read_text())
    n=fixture["n"]
    def unpack(E):
        T={}
        for i,j in E:link(T,i,j)
        return T
    T=unpack(fixture["start"])
    profile=[distances(unpack(E),n) for E in fixture["profile"]]
    A={ij:sum(D[ij] for D in profile) for ij in profile[0]}
    W=len(profile)
    C=sum(d*d for D in profile for d in D.values())
    curr=score(T,n,W,A)+C
    nni=[]
    spr=[]
    for m,v,local,same in all_moves(T,n,W,A):
        if not same:spr.append(v+C)
        if local:nni.append(v+C)
    assert min(spr)<curr<min(nni)
    assert [curr,min(nni),min(spr)]==fixture["totals"]
    for mode in ("NNI","SPR"):
        _,v,h=descend(T,n,W,A,mode)
        assert (not h if mode=="NNI" else bool(h))
        print(mode,"steps",len(h),"final total",v+C)
    print("start, best NNI, best SPR", fixture["totals"])
if __name__=="__main__":
    verify()
    witness()
