#!/usr/bin/env python3
"""Synchronize independently auditable Challenge/Solution interfaces.

No elaboration or kernel verification is performed. Pure definition blocks are
copied; every theorem type is copied exactly, with a proof-library application
in Solution and a deliberate statement hole in Challenge.
"""
from pathlib import Path
import re,json,shutil
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'CoreBounds'
TARGET=ROOT/'palomar/CoreBounds'
SHARED=[]
for file in sorted(LIB.glob('*.lean')):
    s=file.read_text()
    for marker in re.finditer(r'-- BEGIN (?:SHARED|REALIZATION) DEFINITIONS\n([\s\S]*?)-- END (?:SHARED|REALIZATION) DEFINITIONS',s):
        SHARED.append(marker.group(1))
assert SHARED

def binders(header):
    """Names of outer explicit/implicit binders, excluding anonymous instances."""
    names=[]; i=0
    while i<len(header):
        if header[i] not in '({[':
            if header[i]==':': break
            i+=1;continue
        opener=header[i]; end=i+1; stack=[opener]
        pairs={')':'(',']':'[','}':'{'}
        while stack:
            ch=header[end]
            if ch in '([{':stack.append(ch)
            elif ch in ')]}':
                assert stack[-1]==pairs[ch]
                stack.pop()
            end+=1
        if opener!='[':
            content=header[i+1:end-1]
            prefix=content.split(':',1)[0].strip()
            if ':' in content:
                names.extend(prefix.split())
        i=end
    return names

records=[]
for file in sorted(LIB.glob('*.lean')):
    if file.name=='Defs.lean':continue
    s=file.read_text()
    for match in re.finditer(r'(?m)^\s*(?:public\s+)?theorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by\b',s):
        name,header=match.group(1),match.group(2).rstrip()
        records.append({'name':name,'header':header,'module':'CoreBounds.'+file.stem,'arguments':binders(header)})
assert records
head='module\npublic import Mathlib\n\n/-! # Independent core-insertion statement of record\n\nStatus: Partial. Source-reviewed and deliberately uncompiled. The copied\ndefinitions contain no project-proof imports; target holes are intentional.\n-/\n@[expose] public section\n\n'
challenge=head+'\n'.join(SHARED)+'\nnamespace CoreBoundsChallenge\nopen CoreBounds\nopen scoped BigOperators\n\n'
solution='module\npublic import CoreBounds.Main\n'+('public import CoreBounds.Realization\n' if (LIB/'Realization.lean').exists() else '')+'\n/-! # Matching proof applications; uncompiled draft -/\n@[expose] public section\nnamespace CoreBoundsChallenge\nopen CoreBounds\nopen scoped BigOperators\n\n'
audit='module\npublic import CoreBounds.Main\n'+('public import CoreBounds.Realization\n' if (LIB/'Realization.lean').exists() else '')+'\n/-! Run only after building; no executed axiom audit is claimed. -/\n'
for r in records:
    declaration='theorem '+r['name']+r['header']
    challenge+=declaration+' := by\n  sorry\n\n'
    args=' '.join('('+x+' := '+x+')' for x in r['arguments'])
    solution+=declaration+' := by\n  exact CoreBounds.'+r['name']+(' '+args if args else '')+'\n\n'
    audit+='#print axioms CoreBounds.'+r['name']+'\n'
challenge+='end CoreBoundsChallenge\n';solution+='end CoreBoundsChallenge\n'
TARGET.mkdir(parents=True,exist_ok=True)
(TARGET/'Challenge.lean').write_text(challenge)
(TARGET/'Solution.lean').write_text(solution)
(ROOT/'scripts/Audit.lean').write_text(audit)
config={'challenge_module':'CoreBounds.Challenge','solution_module':'CoreBounds.Solution',
 'theorem_names':['CoreBoundsChallenge.'+r['name'] for r in records], 'definition_names':[],
 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(TARGET/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
(ROOT/'scripts/target-records.json').write_text(json.dumps(records,indent=2)+'\n')
print(json.dumps({'target_count':len(records),'definition_blocks':len(SHARED),'status':'source synchronization only'}))
