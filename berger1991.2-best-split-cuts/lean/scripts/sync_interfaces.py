#!/usr/bin/env python3
"""Generate independent, byte-matched Palomar definitions and theorem headers.

The Solution repeats actual proofs, rather than pretending separately declared
inductive model types are definitionally equal to the library's types.
"""
from pathlib import Path
import json
import re
import sys

ROOT=Path(__file__).resolve().parents[1]
NS='BestSplitCuts'
SOURCES=('Defs','Selection','Reduction','Metric','Guarded','UnweightedGuard')
targets=[]
challenge='import Mathlib\n\nnamespace BestSplitCutsChallenge\n'
solution='import Mathlib\n\nnamespace BestSplitCutsChallenge\n'
for module in SOURCES:
    text=(ROOT/NS/(module+'.lean')).read_text()
    body=text.split('namespace '+NS+'\n',1)[1].rsplit('end '+NS,1)[0]
    matches=list(re.finditer(r'^(private )?theorem (\w+)\b',body,re.M))
    replacements=[]
    for match in matches:
        start=match.start()
        by=re.search(r' := by\b',body[match.end():])
        assert by,match.group(2)
        proof_start=match.end()+by.start()
        after=match.end()+by.end()
        # A source theorem proof ends before the next nonempty top-level line.
        newline=body.find('\n',after)
        end=len(body)
        if newline >= 0:
            cursor=newline+1
            while cursor < len(body):
                stop=body.find('\n',cursor)
                if stop < 0: stop=len(body)
                line=body[cursor:stop]
                if line and not line[0].isspace():
                    end=cursor;break
                cursor=stop+1
        name=match.group(2)
        if match.group(1):
            replacements.append((start,end,''))
        else:
            header=body[start:proof_start]
            targets.append({'name':name,'module':module,'header':header})
            replacements.append((start,end,header+' := by\n  sorry\n\n'))
    cbody=body
    for start,end,value in reversed(replacements):
        cbody=cbody[:start]+value+cbody[end:]
    challenge+='\nsection '+module+'\n'+cbody+'end '+module+'\n'
    solution+='\nsection '+module+'\n'+body+'end '+module+'\n'
challenge+='\nend BestSplitCutsChallenge\n'
solution+='\nend BestSplitCutsChallenge\n'
assert len({x['name'] for x in targets})==len(targets)
config={'challenge_module':'BestSplitCuts.Challenge','solution_module':'BestSplitCuts.Solution',
        'theorem_names':['BestSplitCutsChallenge.'+x['name'] for x in targets],
        'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True}
audit='import BestSplitCuts.Main\n\n'+''.join('#print axioms BestSplitCuts.'+x['name']+'\n' for x in targets)
outputs={ROOT/'palomar'/NS/'Challenge.lean':challenge,ROOT/'palomar'/NS/'Solution.lean':solution,
         ROOT/'palomar'/NS/'comparator.json':json.dumps(config,indent=2)+'\n',
         ROOT/'scripts'/'Audit.lean':audit,
         ROOT/'scripts'/'targets.json':json.dumps([{k:v for k,v in x.items() if k!='header'} for x in targets],indent=2)+'\n'}
check='--check' in sys.argv
for path,value in outputs.items():
    if check: assert path.read_text()==value,'Interface drift: '+str(path)
    else: path.write_text(value)
for path in list((ROOT/NS).glob('*.lean'))+[ROOT/'palomar'/NS/'Solution.lean']:
    text=re.sub(r'/\-.*?\-/','',path.read_text(),flags=re.S)
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),path
assert len(re.findall(r'\bsorry\b',challenge))==len(targets)
print(json.dumps({'targets':len(targets),'headers':'exact source copies',
                  'definitions':'independent copies','solution':'actual copied proof scripts',
                  'lean_compiled':False,'mode':'check' if check else 'write'}))
