#!/usr/bin/env python3
"""Synchronize Challenge definitions, target signatures, Solution and audit.

Textual correspondence only. NO Lean kernel checking or compilation occurs.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
NS='SpacedBayes'
CH='SpacedBayesChallenge'
D=(ROOT/NS/'Defs.lean').read_text()
M=(ROOT/NS/'Main.lean').read_text()

def namespace_body(source):
    return source.split('namespace '+NS+'\n',1)[1].rsplit('end '+NS,1)[0].strip()+'\n'

def generate():
    ds=namespace_body(D)
    ms=namespace_body(M)
    matches=list(re.finditer(r'^theorem\s+(\w+)\b',ms,re.M))
    signatures=[]
    for hit in matches:
        terminator=ms.index(':= by',hit.start())
        signatures.append((hit.group(1),ms[hit.start():terminator].rstrip()))
    heads='import Mathlib\n\nset_option autoImplicit false\n\nnamespace '+CH+'\n\n'
    shared=('\nvariable {E O : Type*} [Fintype E] [Fintype O]\n\n')
    challenge=heads+ds+'\n'+shared+'\n'.join(sig+' := by\n  sorry\n' for _,sig in signatures)+'\nend '+CH+'\n'
    # Standalone Solution uses exactly copied definitions and proofs.
    solution=heads+ds+'\n'+ms+'\nend '+CH+'\n'
    audit='import SpacedBayes.Main\n\n'+''.join('#print axioms SpacedBayes.'+n+'\n' for n,s in signatures)
    config={'challenge_module':NS+'.Challenge', 'solution_module':NS+'.Solution',
            'theorem_names':[CH+'.'+n for n,s in signatures],
            'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
            'enable_nanoda':True}
    return {'palomar/'+NS+'/Challenge.lean':challenge,
            'palomar/'+NS+'/Solution.lean':solution,
            'palomar/'+NS+'/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit},len(signatures)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    files,n=generate()
    for name,contents in files.items():
        path=ROOT/name
        if args.check:
            assert path.read_text()==contents, 'out-of-sync '+name
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(contents)
    for name in [NS+'/Defs.lean',NS+'/Main.lean','palomar/'+NS+'/Solution.lean']:
        contents=(ROOT/name).read_text()
        contents=re.sub(r'/\-.*?\-/','',contents,flags=re.S)
        contents=re.sub(r'--[^\n]*','',contents)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',contents)
    print(json.dumps({'targets':n, 'proof_sources_synchronized':True,
                      'source_admissions':0,'lean_compiled':False},indent=2))

if __name__=='__main__':main()
