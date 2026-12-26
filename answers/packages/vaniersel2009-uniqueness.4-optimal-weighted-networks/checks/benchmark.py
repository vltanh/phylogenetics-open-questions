"""Small deterministic signed instances used in the manuscript; optional maximum leaf count."""
import sys
from itertools import combinations
from random import Random
from time import monotonic
from optimize import optimize
from graphs import switched_mask


if __name__=="__main__":
    for n in range(4,int(sys.argv[1])+1 if len(sys.argv)>1 else 8):
        triplets = [(q[(j+1)%3],q[(j+2)%3],q[j]) for q in combinations(range(n),3) for j in range(3)]
        w = [Random(500*n+i).randint(-4,6) for i in range(len(triplets))]
        start = monotonic()
        opt,(root,arcs) = optimize(range(n),2,[(*t,v) for t,v in zip(triplets,w)])
        seconds = monotonic()-start
        mask = switched_mask(n,root,arcs)
        assert opt==sum(v for i,v in enumerate(w) if mask&(1<<i))
        print(n,opt,len(arcs),round(seconds,3),flush=True)
