#!/usr/bin/env python3
"""Independent literal-sequence enumeration of Chan mismatch-profile calibration."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
import json
import numpy as np

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def eigen(k, r, j):
    return sum((-1)**s * 3**(d-s) * choose(j,s)*choose(k-j,d-s)
               for d in range(r+1) for s in range(d+1))

def literal(seq, k, radius):
    words=list(product(range(4),repeat=k))
    counts=Counter(tuple(seq[i:i+k]) for i in range(len(seq)-k+1))
    return [sum(n for w,n in counts.items() if sum(a!=b for a,b in zip(w,u))<=radius)
            for u in words]

def check():
    cases=0
    total_pairs=0
    for length in range(1,5):
        seqs=list(product(range(4),repeat=length))
        seqmat=np.array(seqs,dtype=np.int64)
        pair_hamming=(seqmat[:,None,:]!=seqmat[None,:,:]).sum(axis=2)
        for k in range(1,min(length,3)+1):
            for r in range(k+1):
                v=np.array([literal(s,k,r) for s in seqs],dtype=np.int64)
                norm=(v*v).sum(axis=1)
                squared=norm[:,None]+norm[None,:]-2*(v@v.T)
                sums=[int(squared[pair_hamming==h].sum()) for h in range(length+1)]
                for rho in [Q(0),Q(1,7),Q(1,2),Q(9,10),Q(1)]:
                    same=(1+3*rho)/4
                    diff=(1-rho)/4
                    direct=sum(Q(sums[h],4**length)*same**(length-h)*diff**h for h in range(length+1))
                    expected=2*Q(length-k+1,4**k)*sum(choose(k,j)*3**j*eigen(k,r,j)**2*(1-rho**j) for j in range(1,k+1))
                    assert direct==expected,(length,k,r,rho,direct,expected)
                    cases+=1
                total_pairs+=len(seqs)**2
                if r<k:
                    assert eigen(k,r,1)==3**r*comb(k-1,r)
                else:
                    assert all(eigen(k,r,j)==0 for j in range(1,k+1))
    return {'exact_expectation_cases':cases,'literal_sequence_pairs_per_feature_setting':total_pairs,'max_sequence_length':4,'max_word_length':3,'rates_per_feature':5}

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
