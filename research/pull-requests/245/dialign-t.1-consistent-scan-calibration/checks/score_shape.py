#!/usr/bin/env python3
"""Compute exact fixed-shape tails and certified scan bounds from a JSON model."""
import argparse,json
from pathlib import Path
from fractions import Fraction
from reference import Shape,Fragment,distribution,exact_tail,adjusted_bound

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('model',type=Path)
a=p.parse_args();d=json.loads(a.model.read_text())
shape=Shape(d['lengths'],d['blocks'],[Fragment(tuple(f['left']),tuple(f['right']),f['length']) for f in d['fragments']])
background=tuple(tuple(Fraction(x) for x in row) for row in d['background'])
matrix=tuple(tuple(int(x) for x in row) for row in d['matrix'])
assert len(background)==len(shape.lengths),'one background per physical row required'
assert all(isinstance(x,int) for row in d['matrix'] for x in row),'matrix entries must be integers'
dist,width=distribution(shape,background,matrix)
t=int(d['threshold']);q=exact_tail(dist,t);lam=shape.placement_count*q
out={'compatible_placements':shape.placement_count,'distinct_comparisons':len(shape.edges),
     'column_sizes':[len(c) for c in shape.columns],'elimination_width':width,
     'score_distribution':{str(s):str(v) for s,v in sorted(dist.items())},
     'threshold':t,'fixed_placement_tail':str(q),'expected_exceeding_placements':str(lam),
     'certified_scan_bound':str(min(Fraction(1),lam))}
if 'prior' in d:
 out['catalogue_adjusted_bound']=str(adjusted_bound(shape,dist,t,Fraction(d['prior'])))
 out['calibration_condition']='Threshold is the observed score; shape belongs to a predeclared catalogue with positive priors totaling at most one.'
print(json.dumps(out,indent=2))
