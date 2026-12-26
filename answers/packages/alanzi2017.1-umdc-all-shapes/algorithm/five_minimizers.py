#!/usr/bin/env python3
"""Return every rooted five-taxon UMDC minimizer with exact rational scores.

Use --weights with 15 comma-separated nonnegative integers/fractions in the
paper's gene-tree order, or --law and --exponentials X,Y,Z in (0,1).
Labels 0,1,2,3,4 correspond to a,b,c,d,e. This is an exact five-taxon optimizer.
The bundled cost table lists the independently checked scores for every rooting.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

TABLE = Path(__file__).with_name('five_combinatorial_certificate.json')


def law(kind,x,y,z):
    if kind=='caterpillar':
        a=1-2*x/3-2*y/3+x*y/3+x*y**3/18+x*y**3*z**6/90
        b=y/3-x*y/6-x*y**3/9+x*y**3*z**6/90
        c=y/3-x*y/6-x*y**3/18-2*x*y**3*z**6/45
        d=x/3-x*y/3+x*y**3/18+x*y**3*z**6/90
        e=x*y/6-x*y**3/9+x*y**3*z**6/90
        f=x*y/6-x*y**3/18-2*x*y**3*z**6/45
        h=x*y**3/18+x*y**3*z**6/90
        return [a,b,c,d,e,f,h,h,f,h,h,e,d,h,h]
    if kind=='balanced':
        r=x*y**3*z/15;q=x*y*z*(5-3*y*y)/30;p=q+y*z*(1-x)/3
        c=x/3-x*y*z/3+r;a=1-2*x/3-2*y*z/3+x*y*z/3+r
        return [a,p,p,c,q,q,r,r,q,r,r,q,c,r,r]
    if kind != 'pseudocaterpillar':
        raise ValueError('Unknown five-taxon species law.')
    a=1-2*x/3-2*y/3+4*x*y/9-2*x*y*z**6/45
    b=y*(x*z**6-25*x+30)/90;c=x*(y*z**6-25*y+30)/90
    d=x*y*(z**6+5)/90;e=x*y*(5-2*z**6)/45
    return [a,b,b,c,d,d,d,e,d,d,e,d,c,d,d]


def solve(weights):
    if len(weights)!=15 or any(w<0 for w in weights):
        raise ValueError('Provide exactly 15 nonnegative rational weights.')
    table=json.loads(TABLE.read_text())
    pairs=[[tuple(a) for a in p] for p in table['cherries']]
    splits={a:sum(weights[j] for j,p in enumerate(pairs) if a in p)
            for p in pairs for a in p}
    matching=[sum(splits[a] for a in p) for p in pairs]
    maximum=max(matching);minimum=2*sum(weights)-maximum
    selected=[];penalties=[]
    for k,cost in enumerate(table['costs']):
        u=table['underlying'][k]
        penalty=sum(w*(a-b) for w,a,b in zip(weights,cost,table['pseudo_costs'][u]))
        assert penalty>=0
        if matching[u]==maximum and penalty==0:
            selected.append(table['candidates'][k]);penalties.append(str(penalty))
    assert selected
    return {'labels':'0=a,1=b,2=c,3=d,4=e',
            'weights':[str(w) for w in weights],
            'split_weights':{','.join(map(str,a)):str(v)for a,v in sorted(splits.items())},
            'maximum_pair_weight':str(maximum),'minimum_umdc_score':str(minimum),
            'minimizer_count':len(selected),'all_rooted_minimizers':selected,
            'optimal_pseudocaterpillars':[table['pseudocaterpillars'][i]for i,m in enumerate(matching)if m==maximum],
            'full_support':all(w>0 for w in weights),'arithmetic':'exact rational',
            'scope':'All 105 rooted binary five-taxon topologies, with every finite-data tie retained.'}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--weights',help='15 comma-separated nonnegative integers or fractions.')
    modes.add_argument('--law',choices=['caterpillar','balanced','pseudocaterpillar'])
    parser.add_argument('--exponentials',default='1/2,1/2,1/2',help='Exact X,Y,Z for --law.')
    parser.add_argument('--output',help='Optional output JSON path.')
    args=parser.parse_args()
    if args.weights is not None:
        result=solve([F(x.strip())for x in args.weights.split(',')])
    else:
        xyz=[F(x.strip())for x in args.exponentials.split(',')]
        if len(xyz)!=3 or any(not 0<x<1 for x in xyz):
            parser.error('The three exponential parameters must lie strictly between zero and one.')
        result=solve(law(args.law,*xyz));result['species_law']=args.law
        result['exponential_parameters']=[str(x)for x in xyz]
        if args.law=='caterpillar':
            x,y,z=xyz;result['known_split_boundary_F']=str(18*(1-y)-3*x*y+x*y**3*(2+z**6))
    text=json.dumps(result,indent=2)+'\n'
    if args.output:Path(args.output).write_text(text)
    else:print(text,end='')


if __name__=='__main__':main()
