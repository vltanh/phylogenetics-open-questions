#!/usr/bin/env python3
"""Text-level package audit. This does not elaborate Lean or inspect kernel axioms."""
from pathlib import Path
import json
import re
import runpy

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'


def strip_comments(s):
    out=[]
    i=depth=0
    while i<len(s):
        if s[i:i+2]=='/-':
            depth+=1; i+=2
        elif depth and s[i:i+2]=='-/':
            depth-=1; i+=2
        elif depth:
            i+=1
        elif s[i:i+2]=='--':
            j=s.find('\n',i)
            i=len(s) if j<0 else j
        else:
            out.append(s[i]); i+=1
    assert depth==0, 'Unterminated Lean comment'
    return ''.join(out)


def main():
    sync=runpy.run_path(str(LEAN/'scripts/sync_challenge_defs.py'))
    for path,expected in sync['generate']().items():
        assert path.read_text()==expected, f'Stale generated file {path}'
    proof_files=sorted((LEAN/'WeightedFit').glob('*.lean'))
    solution=LEAN/'palomar/WeightedFit/Solution.lean'
    challenge=LEAN/'palomar/WeightedFit/Challenge.lean'
    for p in proof_files+[solution]:
        source=strip_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|extern)\b',source), p
        assert not re.search(r'\bimport\s+WeightedFit\.Challenge\b',source), p
        assert '@[expose] public section' in source,p
    for p in LEAN.rglob('*.lean'):
        assert p.read_text().splitlines()[0]=='module',p
    csrc=strip_comments(challenge.read_text())
    assert re.findall(r'^public import (\S+)',csrc,re.M)==['Mathlib']
    holes=len(re.findall(r'\bsorry\b',csrc))
    assert holes==len(sync['TARGETS'])
    assert not re.search(r'\b(axiom|admit)\b',csrc)
    comparator=json.loads((LEAN/'palomar/WeightedFit/comparator.json').read_text())
    assert comparator['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    assert len(comparator['theorem_names'])==holes
    result={
        'proof_library_modules':len(proof_files),
        'proof_library_and_solution_sorry_count':0,
        'custom_axiom_declarations':0,
        'challenge_intentional_target_holes':holes,
        'challenge_imports':['Mathlib'],
        'solution_imports_challenge':False,
        'definition_and_target_text_sync':'PASS',
        'module_headers_and_exposed_definitions':'PASS',
        'lean_elaboration_or_kernel_check':'not run',
        'comparator_and_nanoda':'not run',
        'result':'PASS'}
    (ROOT/'checks/source_audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
