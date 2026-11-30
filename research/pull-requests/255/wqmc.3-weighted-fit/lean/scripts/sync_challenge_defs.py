#!/usr/bin/env python3
"""Generate/check independent Palomar definitions and identical theorem signatures.

This script is a text-level consistency check. It does not elaborate or compile Lean.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Score','weightedFit_one_iff','a b u v hu hv'),
 ('Fibre','fibre_positive_iff','t'),
 ('Fibre','fibre_profile','t ht q'),
 ('Fibre','fibre_homothetic_iff','s t'),
 ('Fibre','fibre_fit_one','s t hs ht a'),
 ('Unequal','cat_rigid_unequal','hl hm hne h'),
 ('Symmetry','cat_rigid_left_unequal','hl hm hne h'),
 ('Unequal','bal_rigid_unequal','hl hm hne h'),
 ('Matched','cat_rigid_matched','hl hm hmat h'),
 ('Main','balanced_weights_iff','hl hm'),
 ('Main','balanced_fit_one_iff','hl hm a'),
 ('Main','seven_weights_iff','hl hm'),
 ('Main','seven_fit_one_iff','hl hm a'),
 ('Attachment','internal_attachment_recover',"a b t a' b' t' K₁ K₂ ha hb ht ha' hb' ht' hK₁ hK₂ hsum h₁ h₂"),
 ('Attachment','pendant_attachment_recover',"a b t a' b' t' K hden hden' hsum htip hw"),
]
DEFINITION_MODULES=['Defs','Geometry','Matched','Seven','Main']


def source(module):
    return (ROOT/'WeightedFit'/f'{module}.lean').read_text()


def declarations(text):
    starts=list(re.finditer(r'^(def|abbrev|lemma|theorem)\s+(\w+)\b',text,re.M))
    result=[]
    for i,match in enumerate(starts):
        end=starts[i+1].start() if i+1<len(starts) else text.rfind('\nend WeightedFit')
        block=text[match.start():end].rstrip()
        block=re.sub(r'\n/--[\s\S]*?-/\s*$','',block).rstrip()
        result.append((match[1],match[2],block))
    return result


def generate():
    defs=[]
    for module in DEFINITION_MODULES:
        defs.extend(block for kind,name,block in declarations(source(module)) if kind in ('def','abbrev'))
    headers=[]
    for module,name,args in TARGETS:
        block=next(block for kind,n,block in declarations(source(module)) if n==name)
        header=block[:block.index(':= by')].rstrip()
        header=re.sub(r'^(lemma|theorem)', 'theorem', header)
        headers.append((name,header,args))
    front='module\npublic import Mathlib\n@[expose] public section\nnamespace WeightedFitChallenge\nopen scoped BigOperators\n\n'
    challenge=front+'-- Independent definitions; this file imports no proof-library module.\n\n'+'\n\n'.join(defs)+'\n\n'
    challenge+='\n\n'.join(header+' := by\n  sorry' for _,header,_ in headers)
    challenge+='\n\nend WeightedFitChallenge\n'
    solution='module\npublic import WeightedFit.Main\n@[expose] public section\nnamespace WeightedFitChallenge\nopen WeightedFit\nopen scoped BigOperators\n\n'
    solution+='-- Same signatures, proved from the library. The Challenge is never imported.\n\n'
    solution+='\n\n'.join(header+f' := by\n  exact WeightedFit.{name} {args}' for name,header,args in headers)
    solution+='\n\nend WeightedFitChallenge\n'
    comparator={
        'challenge_module':'WeightedFit.Challenge',
        'solution_module':'WeightedFit.Solution',
        'theorem_names':[f'WeightedFitChallenge.{name}' for _,name,_ in TARGETS],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }
    audit='module\npublic import WeightedFit.Main\n\n-- Inspection commands supplied for a future Lean run; not executed.\n'+''.join(f'#print axioms WeightedFit.{name}\n' for _,name,_ in TARGETS)
    return {
        ROOT/'palomar/WeightedFit/Challenge.lean':challenge,
        ROOT/'palomar/WeightedFit/Solution.lean':solution,
        ROOT/'palomar/WeightedFit/comparator.json':json.dumps(comparator,indent=2)+'\n',
        ROOT/'scripts/Audit.lean':audit,
    }


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for path,expected in generate().items():
        if args.write:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(expected)
        else:
            assert path.read_text()==expected, f'Stale generated file: {path}'
    print(f'PASS: {len(TARGETS)} identical target signatures; independent Challenge; Solution does not import Challenge.')

if __name__=='__main__':
    main()
