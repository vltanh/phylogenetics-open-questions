#!/usr/bin/env python3
"""Exact QuartetSuite threshold calculator for four fully observed DNA sequences."""
from fractions import Fraction as F
from itertools import product, combinations
import argparse, json


def kernel(x, a, b):
    return (1 + 3*x)/4 if a == b else (1-x)/4


def jc_law(pendants, internal):
    if len(pendants) != 4 or any(not 0 <= x <= 1 for x in [*pendants, internal]):
        raise ValueError('Four pendant fidelities and one internal fidelity must lie in [0,1].')
    law = {}
    for state in product(range(4), repeat=4):
        law[state] = sum((F(1,4) * kernel(pendants[0],u,state[0]) *
            kernel(pendants[1],u,state[1]) * kernel(internal,u,v) *
            kernel(pendants[2],v,state[2]) * kernel(pendants[3],v,state[3])
            for u,v in product(range(4),repeat=2)), F(0))
    return law


def summarize(law):
    if not law or any(v < 0 for v in law.values()) or sum(law.values()) != 1:
        raise ValueError('Input must be a normalized nonnegative site-pattern law.')
    def quartet(a,b,c,d):
        return sum((p for z,p in law.items() if z[a] == z[b] and z[c] == z[d] and z[a] != z[c]),F(0))
    q = [quartet(0,1,2,3),quartet(0,2,1,3),quartet(0,3,1,2)]
    pendant = []
    candidates = []
    for a in range(4):
        local=[]
        for b,c in combinations(set(range(4))-{a},2):
            d=(set(range(4))-{a,b,c}).pop()
            triplet=sum((p for z,p in law.items() if z[a] != z[b] and z[b] == z[c]),F(0))
            local.append(triplet-quartet(a,d,b,c))
        candidates.append(local)
        pendant.append(min(local))
    return q, pendant, sum(pendant)/4, candidates


def equal_formulas(x,y):
    p=3*(1+6*x*x+9*x**4-4*x*x*y-8*x**3*y-4*x**4*y)/64
    f=3*(1-x)**2*(4*x*x*y+(x+1)**2)/64
    d=3*(1-x*x)*((4*y+1)*x*x+3)/64
    return p,f,d



def balanced_formulas(x,z,y):
    """Exact paired-cherry source weights; the normalizer includes both minima."""
    p=3*(1+3*x*x+3*z*z+9*x*x*z*z-4*x*z*y*(x+1)*(z+1))/64
    f=3*(1-x)*(1-z)*(4*x*z*y+(x+1)*(z+1))/64
    def candidates(x,z):
        cross=3*(1-x)*(4*x*z*y*(z+1)+(x+1)*(z*z+3))/64
        same=cross+3*z*(1-x)*(z*(x+1)-x*y*(z+1))/8
        return cross,same
    left,right=candidates(x,z),candidates(z,x)
    mean=(min(left)+min(right))/2
    return p,f,mean,left,right


def report(law):
    q,d,mean,_=summarize(law)
    result={'quartet_weights':list(map(str,q)), 'pendant_weights':list(map(str,d)),
            'mean_pendant_weight':str(mean), 'threshold_units':'percent of mean trivial full-split weight',
            'retention_rule':'weight >= c/100 * mean_pendant_weight', 'single_split_intervals':[]}
    for i,split in enumerate(['01|23','02|13','03|12']):
        lower=max(q[j] for j in range(3) if j!=i)
        if mean>0 and lower<q[i]:
            result['single_split_intervals'].append({'split':split,'lower_exclusive':str(100*lower/mean),
                'upper_inclusive':str(100*q[i]/mean)})
    return result


def fasta_law(path):
    seqs=[]
    for line in open(path):
        line=line.strip()
        if not line: continue
        if line.startswith('>'): seqs.append('')
        elif not seqs: raise ValueError('Sequence before first FASTA header.')
        else: seqs[-1]+=line.upper()
    if len(seqs)!=4 or not seqs[0] or len({len(s) for s in seqs})!=1:
        raise ValueError('Exactly four nonempty equal-length sequences are required.')
    if set(''.join(seqs))-set('ACGT'):
        raise ValueError('Use fully observed A/C/G/T only; no gaps or ambiguity.')
    counts={}
    for col in zip(*seqs):
        z=tuple('ACGT'.index(c) for c in col)
        counts[z]=counts.get(z,0)+1
    return {z:F(c,len(seqs[0])) for z,c in counts.items()}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--fasta')
    group.add_argument('--jc',nargs=2,metavar=('PENDANT_FIDELITY','INTERNAL_FIDELITY'))
    group.add_argument('--jc-cherries',nargs=3,metavar=('LEFT_FIDELITY','RIGHT_FIDELITY','INTERNAL_FIDELITY'))
    args=parser.parse_args()
    if args.fasta: law=fasta_law(args.fasta)
    elif args.jc_cherries:
        x,z,y=map(F,args.jc_cherries)
        law=jc_law([x,x,z,z],y)
    else:
        x,y=map(F,args.jc)
        law=jc_law([x]*4,y)
    print(json.dumps(report(law),indent=2))


if __name__=='__main__': main()
