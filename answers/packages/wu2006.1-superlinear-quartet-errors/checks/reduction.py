"""Pad a complete rooted triplet profile to complete unweighted quartets.

A triplet record [a,b,c] requests ab|c. A quartet record [a,b,c,d]
requests ab|cd. Original labels are integers 0,...,m-1; padding follows.
"""
from itertools import combinations
from math import comb


def pad(m,triplets,r):
    if m<3 or r<1: raise ValueError('need at least three original and one new taxon')
    by_set={}
    for a,b,c in triplets:
        s=tuple(sorted((a,b,c)))
        if not (0<=s[0]<s[1]<s[2]<m) or s in by_set:
            raise ValueError('incorrect or repeated triplet labels')
        by_set[s]=(a,b,c)
    if len(by_set)!=comb(m,3): raise ValueError('provide one triplet per three-set')
    for a,b,c,d in combinations(range(m+r),4):
        # The rooted padding caterpillar keeps earlier padding labels closer.
        if d<m: yield a,b,c,d                         # public four-X caterpillar
        elif c<m: yield (*by_set[(a,b,c)],d)          # one outgroup
        elif b<m: yield a,b,c,d                       # the planted split
        elif a<m: yield b,c,d,a                       # rooted padding into outside
        else: yield a,b,c,d                           # four padding labels


if __name__=='__main__':
    import argparse,json,sys
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int)
    p.add_argument('r',type=int)
    p.add_argument('triplets',help='JSON list, or - for standard input')
    args=p.parse_args()
    if args.triplets=='-': data=json.load(sys.stdin)
    else:
        with open(args.triplets,encoding='utf-8') as f:data=json.load(f)
    # Stream one compact record per row so the reduction needs no quartet table in RAM.
    for quartet in pad(args.m,data,args.r): print(json.dumps(quartet,separators=(',',':')))
