"""Certify an unrooted DNA tree using quartets containing one reference taxon."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
import math
from pathlib import Path

import numpy as np
from mpmath import iv

from infer_quartet import DNA, PATTERNS, SPLITS, read_fasta, topology_certificate


def assemble(leaves, triples, names):
    """BUILD on a complete set of rooted triple calls. Verify every split recursively."""
    if len(leaves) == 1:
        return "'" + names[next(iter(leaves))].replace("'", "''") + "'"
    adjacency = {i:set() for i in leaves}
    for x,y,z in triples:
        adjacency[x].add(y); adjacency[y].add(x)
    pending = set(leaves); groups = []
    while pending:
        seen = {min(pending)}; stack = list(seen)
        while stack:
            for j in adjacency[stack.pop()] - seen:
                stack.append(j); seen.add(j)
        pending -= seen; groups.append(seen)
    if len(groups) != 2:
        raise ValueError('the complete triple calls do not describe a binary tree')
    children = []
    for group in groups:
        children.append(assemble(group, [t for t in triples if all(x in group for x in t)], names))
    return '(' + ','.join(children) + ')'


def infer_tree(names, records, ref, delta, pi=None):
    if len(names)<4:
        raise ValueError('at least four taxa are required')
    ingroup = set(range(len(names))) - {ref}
    calls = math.comb(len(ingroup),3)
    budget = iv.mpf(str(delta))/calls
    # Every column uses one byte per leaf and integer codes 0..3.
    lookup = np.zeros(256,dtype=np.uint8)
    for i,b in enumerate(DNA): lookup[ord(b)]=i
    sites = [lookup[np.frombuffer(seq.encode('ascii'),dtype=np.uint8)] for seq in records]
    refcode = sites[ref]*64
    triples, unresolved = [], []
    for i,j,k in combinations(sorted(ingroup),3):
        taxa = [ref,i,j,k]
        code = refcode+sites[i]*16+sites[j]*4+sites[k]
        counts = dict(zip(PATTERNS,map(int,np.bincount(code,minlength=256))))
        passed = [s for s,ok in enumerate(topology_certificate(counts,budget,pi)) if ok]
        if len(passed)==1:
            _,third,x,y = SPLITS[passed[0]]
            triples.append((taxa[x],taxa[y],taxa[third]))
        else:
            unresolved.append([names[i],names[j],names[k]])
    out = {'reference':names[ref],'taxa':len(names),'sites':len(records[0]),'confidence':1-delta,
           'anchored_quartets':calls,'certified_calls':len(triples),'unrooted_newick':None}
    if not unresolved:
        try:
            subtree = assemble(ingroup, triples, names)
            rname = "'"+names[ref].replace("'","''")+"'"
            out['unrooted_newick'] = '('+rname+','+subtree[1:-1]+');'
            return out
        except ValueError:
            out['incompatible_calls'] = True
    out['certified_rooted_triples'] = [[names[x],names[y],names[z]] for x,y,z in triples]
    out['unresolved_triples'] = unresolved
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('alignment'); p.add_argument('--reference',help='taxon label; default first FASTA record')
    p.add_argument('--delta',type=float,default=.05)
    p.add_argument('--frequencies',help='known positive variable-site frequencies in A,C,G,T order')
    args = p.parse_args(); iv.dps=50
    try:
        names,records = read_fasta(x.strip() for x in Path(args.alignment).read_text().splitlines() if x.strip())
        ref=names.index(args.reference) if args.reference is not None else 0
        pi = [Fraction(z.strip()) for z in args.frequencies.split(',')] if args.frequencies else None
        if pi is not None and (len(pi)!=4 or min(pi)<=0 or sum(pi)!=1):
            raise ValueError('frequencies must be four positive numbers summing to one')
        if not 0<args.delta<1: raise ValueError('delta must be in (0,1)')
        print(json.dumps(infer_tree(names,records,ref,args.delta,pi),indent=2))
    except (ValueError, ZeroDivisionError) as e:
        p.exit(2,f'Inference failed: {e}\n')

if __name__=='__main__':
    main()
