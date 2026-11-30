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
    proof_files=sorted((LEAN/'AstralRatio').glob('*.lean'))
    solution=LEAN/'palomar/AstralRatio/Solution.lean'
    challenge=LEAN/'palomar/AstralRatio/Challenge.lean'
    original=challenge.read_text()
    begin,end=sync['BEGIN'],sync['END']
    assert original.count(begin)==original.count(end)==1
    i,j=original.index(begin),original.index(end)+len(end)
    assert original[i:j]==sync['shared'](), 'Stale independent definitions'
    for p in proof_files+[solution]:
        source=strip_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b',source), p
        assert not re.search(r'\bimport\s+AstralRatio\.Challenge\b',source), p
        assert '@[expose] public section' in source,p
    for p in LEAN.rglob('*.lean'):
        assert p.read_text().splitlines()[0]=='module',p
    csrc=strip_comments(challenge.read_text())
    assert re.findall(r'^public import (\S+)',csrc,re.M)==['Mathlib']
    holes=len(re.findall(r'\bsorry\b',csrc))
    assert not re.search(r'\b(axiom|admit)\b',csrc)
    comparator=json.loads((LEAN/'palomar/AstralRatio/comparator.json').read_text())
    assert comparator['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    assert len(comparator['theorem_names'])==holes
    def signature(source,name):
        match=re.search(r'^theorem '+re.escape(name)+r'\b',source,re.M)
        assert match, f'Missing target {name}'
        head=re.split(r':=\s*by\b',source[match.start():],maxsplit=1)[0]
        assert ':=' not in head, f'Unexpected declaration syntax for {name}'
        return re.sub(r'\s+',' ',head).strip()
    modules={p.stem:p.read_text() for p in proof_files}
    for target in comparator['theorem_names']:
        assert target.startswith('AstralRatioChallenge.'), target
        name=target.rsplit('.',1)[-1]
        found=[module for module,source in modules.items()
               if re.search(r'^theorem '+re.escape(name)+r'\b',source,re.M)]
        assert len(found)==1,(name,found)
        source=sync['declaration'](found[0],name)
        expected=signature(source,name)
        assert signature(csrc,name)==expected, f'Challenge signature drift: {name}'
        assert signature(strip_comments(solution.read_text()),name)==expected, f'Solution signature drift: {name}'
    result={
        'proof_library_modules':len(proof_files),
        'proof_library_and_solution_sorry_count':0,
        'custom_axiom_declarations':0,
        'challenge_intentional_target_holes':holes,
        'challenge_imports':['Mathlib'],
        'solution_imports_challenge':False,
        'independently_copied_declarations':sum(len(g[3]) for g in sync['GROUPS']),
        'target_signatures_compared_to_library':holes,
        'definition_and_target_text_sync':'PASS',
        'module_headers_and_exposed_definitions':'PASS',
        'lean_elaboration_or_kernel_check':'not run',
        'comparator_and_nanoda':'not run',
        'result':'PASS'}
    (ROOT/'checks/source_audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
