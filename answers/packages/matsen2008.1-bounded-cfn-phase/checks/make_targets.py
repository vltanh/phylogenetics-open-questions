#!/usr/bin/env python3
"""Synchronize the independent Palomar target headers with the proof library."""
from pathlib import Path
import json,re,argparse
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('observedAt_fourier','Lemma 2.1','T p s1 s2 s3 s4'),
 ('triple_sos','Lemma 2.2, identity','a b x y z w'),
 ('triple_polynomial_zero_iff','Lemma 2.2, equality case',"ha hab hx hx' hy hy' hz hz' hw hw'"),
 ('component_triple_bound','Lemma 2.2, component inequality','hband hp T'),
 ('component_equality','Lemma 2.2, equality support','hband hp T heq'),
 ('common_threshold_iff','Theorem 2.3, exact threshold','hband'),
 ('common_witness','Theorem 2.3, explicit construction','hband hr0 hr1 hrel'),
 ('common_boundary_singleton','Theorem 3.1, singleton intersection','hband heq q'),
 ('boundary_support','Theorem 3.1, every positive component','hband heq hcommon v p hv hp hq i hi'),
 ('balanced_weights_unique','Proposition 3.2','ha hab heq hs h13 h14 h23 h24'),
 ('bump_moments','Theorem 4.1, explicit perturbation identities','hab hc T h h0 j'),
 ('common_perturbation','Theorem 4.1, transformed budget criterion','hband hr hrel h h0 hb'),
 ('explicit_common_cube','Theorem 4.1, positive closed cube','hband hth'),
 ('inward_step_properties','Corollary 4.2','hband hint hth'),
]

def headers():
    found={}
    for p in sorted((ROOT/'lean/BoundedCFN').glob('*.lean')):
        s=p.read_text()
        for name,_,_ in TARGETS:
            m=re.search(r'(?m)^theorem '+name+r'\b',s)
            if m:
                end=s.index(':= by',m.end())
                found[name]=(s[m.start():end].rstrip(),str(p.relative_to(ROOT)))
    if len(found)!=len(TARGETS):raise ValueError('Missing target header')
    return found

def generate(check=False):
    hs=headers()
    challenge='import BoundedCFN.Defs\n\nnoncomputable section\n\n/-! Independent statements, with intentional challenge proof holes only. -/\nnamespace BoundedCFNChallenge\nopen BoundedCFN\nopen scoped BigOperators\n\n'
    solution='import BoundedCFN.Main\n\nnamespace BoundedCFNChallenge\nopen BoundedCFN\nopen scoped BigOperators\n\n'
    for name,source,args in TARGETS:
        header=hs[name][0]
        challenge+='/- '+source+' -/\n'+header+' := by\n  sorry\n\n'
        solution+='/- '+source+' -/\n'+header+' := by\n  exact BoundedCFN.'+name+' '+args+'\n\n'
    challenge+='end BoundedCFNChallenge\n';solution+='end BoundedCFNChallenge\n'
    dest=ROOT/'lean/palomar/BoundedCFN'
    for name,data in [('Challenge.lean',challenge),('Solution.lean',solution)]:
        p=dest/name
        if check:
            if p.read_text()!=data:raise ValueError(f'{p.name} is not synchronized')
        else:p.write_text(data)
    cfg={"challenge_module":"BoundedCFN.Challenge","solution_module":"BoundedCFN.Solution",
      "theorem_names":["BoundedCFNChallenge."+n for n,_,_ in TARGETS],"definition_names":[],
      "permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
    data=json.dumps(cfg,indent=2)+'\n'
    if check:
        if (dest/'comparator.json').read_text()!=data:raise ValueError('Comparator targets differ')
    else:(dest/'comparator.json').write_text(data)
    extras={
      'Audit.lean':'import BoundedCFN.Main\n\n'+''.join('#print axioms BoundedCFN.'+n+'\n' for n,_,_ in TARGETS),
      'TARGETS.json':json.dumps([{'name':n,'source':s,'module':hs[n][1]} for n,s,_ in TARGETS],indent=2)+'\n'}
    for name,data in extras.items():
        p=ROOT/'lean/scripts'/name
        if check:
            if p.read_text()!=data:raise ValueError(f'{name} is not synchronized')
        else:p.write_text(data)
    return len(TARGETS)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    print(f'{generate(a.check)} exact target headers '+('checked' if a.check else 'written'))
