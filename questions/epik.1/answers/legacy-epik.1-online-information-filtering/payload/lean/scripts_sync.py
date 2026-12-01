#!/usr/bin/env python3
"""Mechanical independent Challenge/Solution construction; no Lean kernel verification."""
from pathlib import Path
import re,json,sys
ROOT=Path(__file__).resolve().parent
ns='OnlineMI'
base=(ROOT/ns/'Defs.lean').read_text()
main=(ROOT/ns/'Main.lean').read_text()
basebody=base.split('namespace OnlineMI\n',1)[1].rsplit('end OnlineMI',1)[0].rstrip()
mainbody=main.split('namespace OnlineMI\n',1)[1].rsplit('end OnlineMI',1)[0].strip()
starts=list(re.finditer(r'^theorem\s+(\w+)\b',mainbody,re.M))
head='import Mathlib\nset_option autoImplicit false\nopen scoped NNRat\nnamespace OnlineMIChallenge\n\n'+basebody+'\n\n'
signatures=[]
for i, m in enumerate(starts):
    end = starts[i + 1].start() if i + 1 < len(starts) else len(mainbody)
    declaration = mainbody[m.start():end]
    proof = re.search(r'\s:=\s*(?:by|rfl)\b', declaration)
    if proof is None:
        raise ValueError(f"Cannot locate the proof of {m.group(1)}")
    signatures.append((m.group(1), declaration[:proof.start()].rstrip()))
challenge=head+'\n\n'.join(s+' := by\n  sorry' for n,s in signatures)+'\nend OnlineMIChallenge\n'
solution=head+mainbody+'\nend OnlineMIChallenge\n'
config={'challenge_module':'OnlineMI.Challenge','solution_module':'OnlineMI.Solution',
        'theorem_names':['OnlineMIChallenge.'+n for n,s in signatures],
        'definition_names':[], 'permitted_axioms':['propext','Classical.choice','Quot.sound'],
        'enable_nanoda':True}
files={'palomar/OnlineMI/Challenge.lean':challenge,'palomar/OnlineMI/Solution.lean':solution,
       'palomar/OnlineMI/comparator.json':json.dumps(config,indent=2)+'\n',
       'scripts/Audit.lean':'import OnlineMI.Main\n'+''.join('#print axioms OnlineMI.'+n+'\n' for n,s in signatures)}
if len(sys.argv)>1 and sys.argv[1]=='--check':
    for p,s in files.items():assert (ROOT/p).read_text()==s,p
else:
    for p,s in files.items():
        (ROOT/p).parent.mkdir(parents=True,exist_ok=True)
        (ROOT/p).write_text(s)
for txt in (base,main,solution):
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',re.sub(r'--[^\n]*','',re.sub(r'/\-.*?\-/','',txt,flags=re.S)))
print('Synchronized',len(signatures),'theorems; canonical and Solution contain no source admissions.')
