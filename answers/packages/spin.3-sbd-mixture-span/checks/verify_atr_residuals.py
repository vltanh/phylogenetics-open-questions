#!/usr/bin/env python3
"""Regressions distinguishing complete SBD/ATR and fixed/variable constraints."""
from fractions import Fraction as F
from invariants import residuals
import json
pi=['1/3']*3
cycle={'0,1':1,'1,2':1,'2,0':1}
a=residuals(pi,cycle,'sbd')
b=residuals(pi,cycle,'atr')
assert a['all_constraints_zero'] and not b['all_constraints_zero']
assert all(F(x)==0 for r in b['singleton_residuals'] for x in r)
assert any(F(x)!=0 for r in b['pair_symmetry_residuals'].values() for x in r.values())
diagonal={'0,0,0':1,'1,1,1':2,'2,2,2':3}
assert not residuals(pi,diagonal,'atr')['all_constraints_zero']
assert residuals(pi,diagonal,'atr',True)['all_constraints_zero']
assert residuals(pi,diagonal,'sbd',True)['all_constraints_zero']
assert residuals(['1/6','1/3','1/2'],diagonal,'atr')['all_constraints_zero']
try:
    residuals(['1/2','1/2'],{'0,0':1,'1,1':1},'atr')
except ValueError: pass
else: raise AssertionError('binary ATR must not be silently classified')
assert residuals(pi,{'0':1,'1':1,'2':1},'atr')['all_constraints_zero']
print(json.dumps({'status':'passed','cases':['SBD-compatible asymmetric pair','fixed versus variable composition',
    'correct fixed composition','binary ATR rejected','one-taxon ATR'],
    'arithmetic':'exact rational','statistical_calibration':'not claimed'},indent=2))
