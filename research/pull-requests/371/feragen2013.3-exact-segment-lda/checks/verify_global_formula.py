#!/usr/bin/env python3
"""Structural and exact finite-chain regressions; no QE backend is run."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import json
from global_formula import (Compiler,variable,term,eq,le,lt,And,Or,Not,Ex,All,
    prenex,assemble,stats)

checks=0
def check(value):
    global checks
    assert value
    checks+=1

# Interleaving independently bound quantifiers must preserve semantics, including
# negation, different leading quantifiers, alternation and a free parameter.
vs=[variable('x'+str(i)) for i in range(4)]; t=variable('t')
left=[Ex([vs[0]],All([vs[1]],le(vs[0]*vs[1],t))),
      All([vs[0]],Ex([vs[1]],eq(vs[0]+vs[1],t)))]
right=[Ex([vs[2]],All([vs[3]],lt(vs[2]*vs[3],t))),
       All([vs[2]],Ex([vs[3]],le(vs[2]+vs[3],t)))]
for a,b,neg,op in product(left,right,[False,True],[And,Or]):
    f=op(Not(a) if neg else a,b); ps,m=prenex(f); g=assemble(ps,m)
    for free in range(-2,3):
        check(f.evaluate({'t':free},[-1,0,1])==g.evaluate({'t':free},[-1,0,1]))
    check(f.variables()==g.variables()=={'t'})

root=Path(__file__).resolve().parent
example=json.loads((root/'global_example.json').read_text())
reports=[]
for objective in ['lda','pca']:
    for free in [False,True]:
        c=Compiler(example)
        f,ends=c.lda(example['A'],example['B'],free) if objective=='lda' else c.pca(example['X'],free)
        st=stats(f); reports.append({'objective':objective,'free_endpoints':free,**st})
        check(st['quantifier_prefix']==(['ex','all','ex'] if objective=='lda' else ['ex','all']))
        check(st['maximum_degree']==(3 if objective=='lda' else 2))
        expected={'sc'}|({x.args[0] for x in ends} if free else set())
        check(set(st['free_variables'])==expected)
        check(assemble(*prenex(f)).variables()==expected)
        check('Exists[' in f.render('wolfram') and 'ex({' in f.render())

# Changing the number of observations does not add quantifier blocks.
line={'dimension':1,'cells':[{'eq':[],'ge':[]}]}
for n in range(1,7):
    c=Compiler(line); f,_=c.lda([[i] for i in range(n)],[[i+1] for i in range(n)])
    check(stats(f)['quantifier_prefix']==['ex','all','ex'])

# An actual geodesic in a wedge of two Euclidean planes passes through zero.
c=Compiler(example); p=[term(x) for x in [3,4,0,0]]; q=[term(x) for x in [0,0,0,2]]
local,matrix,meta=c.path_payload(p,q,term(7))
vertices=[[3,4,0,0],[0,0,0,0],[0,0,0,2],[0,0,0,2],[0,0,0,2]]
env={}
for symbolic,point in zip(meta['vertices'][1:-1],vertices[1:-1]):
    env.update({v.args[0]:Q(x) for v,x in zip(symbolic,point)})
env.update({v.args[0]:Q(x) for v,x in zip(meta['lengths'],[5,2,0,0])})
for k,row in enumerate(meta['selectors']):
    for j,v in enumerate(row): env[v.args[0]]=Q(j==(0 if k==0 else 1))
check(matrix.evaluate(env))
check(set(env)=={v.args[0] for v in local})
# A false length, nonbinary selector, nonexistent common cell and negative length
# must fail even before any global minimization is attempted.
bad=dict(env); bad[meta['lengths'][0].args[0]]=4; check(not matrix.evaluate(bad))
bad=dict(env); bad[meta['selectors'][0][0].args[0]]=Q(1,2); check(not matrix.evaluate(bad))
bad=dict(env); bad[meta['selectors'][0][0].args[0]]=0;bad[meta['selectors'][0][1].args[0]]=1;check(not matrix.evaluate(bad))
bad=dict(env);bad[meta['lengths'][0].args[0]]=-5;check(not matrix.evaluate(bad))

for invalid in [dict(line,dimension=0),dict(line,cells=[])]:
    try: Compiler(invalid)
    except ValueError: checks+=1
    else: raise AssertionError('invalid complex accepted')
try: Compiler(example).lda([[1,1,1,1]],example['B'])
except ValueError: checks+=1
else: raise AssertionError('off-complex observation accepted')
try: Compiler(line).lda([[0.1]],[[1]])
except TypeError: checks+=1
else: raise AssertionError('inexact float accepted')

report={'checks_passed':checks,'QE_backend_executed':False,'Lean_executed':False,
        'fixture':'two Euclidean planes glued at the origin','formulas':reports}
(root/'global_formula_checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
