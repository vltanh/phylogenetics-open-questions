#!/usr/bin/env python3
"""Evaluate the theorem's bound from a supplied certified L1 margin.

Example: python checks/risk_bound.py --alphabet 2 --gap 1 --histogram 1:200
This is a bound calculator; it neither estimates the margin nor runs phylogenetic ML.
"""
import argparse,json,math

p=argparse.ArgumentParser()
p.add_argument('--alphabet',type=int,required=True,help='number of whole-site patterns, e.g. 4^n')
p.add_argument('--gap',type=float,required=True,help='certified single-site L1 margin in (0,2]')
p.add_argument('--histogram',nargs='+',required=True,help='length:count pairs')
p.add_argument('--log-tolerance',type=float,default=0)
a=p.parse_args()
assert a.alphabet>=1 and 0<a.gap<=2 and a.log_tolerance>=0
hist=[tuple(map(int,x.split(':'))) for x in a.histogram]
assert all(l>=1 and n>=0 for l,n in hist)
assert len({l for l,_ in hist})==len(hist),'Combine duplicate length classes first'
N=sum(n for _,n in hist)
log_types=sum(a.alphabet**l*math.log1p(n) for l,n in hist)
log_exact=log_types+N*math.log1p(-a.gap*a.gap/8)+a.log_tolerance/2
log_exponential=log_types-N*a.gap*a.gap/8+a.log_tolerance/2
print(json.dumps({'loci':N,'log_type_count':log_types,'log_geometric_bound':log_exact,
 'log_exponential_bound':log_exponential,'risk_upper_bound':math.exp(min(0,log_exact)),
 'input_margin_is_assumed_certified':True},indent=2))
