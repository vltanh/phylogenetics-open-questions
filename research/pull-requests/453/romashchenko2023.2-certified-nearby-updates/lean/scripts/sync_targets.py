#!/usr/bin/env python3
"""Generate/check independent Palomar sources from the canonical proof draft.

This is a textual fidelity audit, not Lean elaboration or kernel checking.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
NS='NearbyUpdates'
PUBLIC='NearbyUpdatesChallenge'

def body(text):
    return text.split('namespace '+NS+'\n',1)[1].rsplit('end '+NS,1)[0].strip()+'\n'

def expected():
    defs=body((ROOT/NS/'Defs.lean').read_text())
    proofs=body((ROOT/NS/'Main.lean').read_text())
    starts=list(re.finditer(r'^theorem (\w+)\b',proofs,re.M))
    signatures=[]
    for m in starts:
        end=proofs.index(':= by',m.start())
        signatures.append((m.group(1),proofs[m.start():end].rstrip()))
    header='import Mathlib\n\nset_option autoImplicit false\n\nopen scoped NNRat\n\nnamespace '+PUBLIC+'\n\n'+defs+'\n'
    footer='\nend '+PUBLIC+'\n'
    challenge=header+'\n\n'.join(sig+' := by\n  sorry' for name,sig in signatures)+footer
    solution=header+proofs+footer
    comparator={
        'challenge_module':NS+'.Challenge','solution_module':NS+'.Solution',
        'theorem_names':[PUBLIC+'.'+name for name,sig in signatures],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True}
    audit='import NearbyUpdates.Main\n\n'+''.join('#print axioms '+NS+'.'+name+'\n' for name,sig in signatures)
    return {'palomar/'+NS+'/Challenge.lean':challenge,
            'palomar/'+NS+'/Solution.lean':solution,
            'palomar/'+NS+'/comparator.json':json.dumps(comparator,indent=2)+'\n',
            'scripts/Audit.lean':audit},len(signatures)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    files,count=expected()
    for rel,text in files.items():
        p=ROOT/rel
        if args.check:
            assert p.read_text()==text, 'stale generated interface: '+rel
        else:
            p.write_text(text)
    for p in [ROOT/NS/'Defs.lean',ROOT/NS/'Main.lean',ROOT/'palomar'/NS/'Solution.lean']:
        text=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
        text=re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text),p
    manifest=json.loads((ROOT/'lake-manifest.json').read_text())
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    print(json.dumps({'target_count':count,'interfaces_synchronized':True,
                      'source_admissions':0,'lean_compiled':False},indent=2))

if __name__=='__main__':main()
