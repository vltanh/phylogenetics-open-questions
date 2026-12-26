#!/usr/bin/env python3
"""Exact header/definition sync without invoking Lean."""
from pathlib import Path
import re
import json
import argparse

root=Path(__file__).resolve().parent
source=(root/'YuleFitch/Finite.lean').read_text()
T=[('join_comm','U V'),('join_singleton_mem','s V'),('join_singleton_eq','s V hs'),
   ('exclude_implies_two_bad','s U V h'),('nonsingleton_implies_union','s U V h'),
   ('rectangular_parabola','b'),('barrier_equations','b'),
   ('rectangular_certificate_optimal','rho a b h₁ h₂'),
   ('boundBad_range','rho h0 h1'),('boundBad_root','rho h0 h1')]

def section(name,kind):
    pattern=r'(?m)^(?:noncomputable )?'+kind+' '+re.escape(name)+r'\b'
    start=re.search(pattern,source).start()
    if kind=='theorem':
        stop=source.index(':= by',start)
        return source[start:stop]+':= by\n'
    nextblock=source.index('\n\n',start)
    return source[start:nextblock+1]

shared=("namespace YuleFitch\nopen Finset\nvariable {α : Type*} [DecidableEq α]\n\n"
        +section('join','def')+section('boundBad','def')+"\nend YuleFitch\n")
lead="\nnamespace YuleFitchChallenge\nopen YuleFitch Finset\nvariable {α : Type*} [DecidableEq α]\n\n"
challenge='import Mathlib\n\n'+shared+lead
solution='import YuleFitch.Main\n'+lead
for name,args in T:
    head=section(name,'theorem')
    challenge+=head+'  sorry\n\n'
    solution+=head+'  exact YuleFitch.'+name+' '+args+'\n\n'
challenge+='end YuleFitchChallenge\n'
solution+='end YuleFitchChallenge\n'
config=dict(challenge_module='YuleFitch.Challenge',solution_module='YuleFitch.Solution',
            theorem_names=['YuleFitchChallenge.'+x for x,_ in T], definition_names=[],
            permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True)
output={root/'palomar/YuleFitch/Challenge.lean':challenge,
        root/'palomar/YuleFitch/Solution.lean':solution,
        root/'palomar/YuleFitch/comparator.json':json.dumps(config,indent=2)+'\n',
        root/'scripts/Audit.lean':'import YuleFitch.Solution\n\n'+'\n'.join('#print axioms YuleFitchChallenge.'+x for x,_ in T)+'\n'}
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');opts=parser.parse_args()
for p,s in output.items():
    if opts.check: assert p.read_text()==s,('stale',p)
    else:
        p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
for p in root.rglob('*.lean'):
    if p.name=='Challenge.lean':continue
    data=re.sub(r'/-.*?-/','',p.read_text(),flags=re.S)
    data=re.sub(r'--[^\n]*','',data)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',data),p
print('10 target headers and shared definitions synchronized; source admission scan passed.')
