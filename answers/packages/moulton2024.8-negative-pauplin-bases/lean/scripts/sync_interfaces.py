#!/usr/bin/env python3
"""Generate independent Challenge and matching Solution; --check makes no writes."""
from pathlib import Path
import json,re,sys
ROOT=Path(__file__).resolve().parents[1]
targets=json.loads((ROOT/'scripts/targets.json').read_text())

def declaration(t):
    s=(ROOT/t['source']).read_text()
    found=re.search(r'\btheorem\s+'+re.escape(t['name'])+r'\b[\s\S]*?(?=\s*:=\s*by)',s)
    assert found,t['name']
    return found.group(0).rstrip()

def explicit_arguments(header):
    s=header[len('theorem '):]
    s=s[len(s.split()[0]):].lstrip()
    args=[]
    while s and s[0] in '({[':
        opening=s[0]; closing={'(':')','{':'}','[':']'}[opening]
        stack=[];end=None
        for j,c in enumerate(s):
            if c in '({[':stack.append(c)
            elif c in ')}]':
                assert stack and {'(':')','{':'}','[':']'}[stack.pop()]==c
                if not stack:end=j;break
        assert end is not None
        inside=s[1:end]
        if opening=='(':
            assert ':' in inside,inside
            names=inside.split(':',1)[0].split()
            assert all(re.match(r"^[A-Za-z_][A-Za-z_0-9']*$",x) for x in names),names
            args.extend(names)
        s=s[end+1:].lstrip()
    assert s.startswith(':'),s
    return args

prefix='namespace NegativePauplinChallenge\nopen NegativePauplin\nopen scoped BigOperators Matrix\n\n'
defs=(ROOT/'NegativePauplin/Defs.lean').read_text()
challenge=defs+'\n'+prefix
solution='import NegativePauplin.Classification\n\n'+prefix
for t in targets:
    head=declaration(t)
    challenge+='-- '+t['paper']+'\n'+head+' := by\n  sorry\n\n'
    args=' '.join(explicit_arguments(head))
    solution+='-- '+t['paper']+'\n'+head+' := by\n  exact NegativePauplin.'+t['name']+(' '+args if args else '')+'\n\n'
challenge+='end NegativePauplinChallenge\n';solution+='end NegativePauplinChallenge\n'
config={'challenge_module':'NegativePauplin.Challenge','solution_module':'NegativePauplin.Solution','theorem_names':['NegativePauplinChallenge.'+t['name'] for t in targets],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
outputs={'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(config,indent=2)+'\n'}
for name,content in outputs.items():
    p=ROOT/'palomar/NegativePauplin'/name
    if '--check' in sys.argv:
        assert p.read_text()==content, f'{name} differs from generated source'
    else:p.write_text(content)
for p in list((ROOT/'NegativePauplin').glob('*.lean'))+[ROOT/'palomar/NegativePauplin/Solution.lean']:
    assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()),p
    assert not re.search(r'(?m)^\s*(axiom|constant)\s',p.read_text()),p
print(f'{len(targets)} literal signatures match; definition copy matches; no source proof holes/custom axioms')
