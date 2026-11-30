#!/usr/bin/env python3
"""Regenerate independent statement snapshots; never executes Lean."""
from pathlib import Path
import re,json
P=Path(__file__).resolve().parents[1]
L=P/'lean';targets=[]
for name in ['Graph','Algebra','Main']:
    txt=(L/'PairwiseBlob'/f'{name}.lean').read_text()
    for m in re.finditer(r'(?m)^theorem ([^\s(]+)',txt):
        start=m.start();end=txt.index(' := by',start)
        header=txt[start:end]
        targets.append((m.group(1),header,name))
def binders(header):
    rest=header[header.index('theorem ')+8:]
    rest=rest[rest.index(' '):] if ' ' in rest else ''
    depth=0;start=None;kind=None;out=[]
    for i,c in enumerate(rest):
        if c in '({[':
            if depth==0:start=i;kind=c
            depth+=1
        elif c in ')}]':
            depth-=1
            if depth==0:
                chunk=rest[start+1:i]
                if kind!='[' and ':' in chunk:
                    out.extend(chunk.split(':',1)[0].split())
        elif c==':' and depth==0:break
    return out
D=(L/'PairwiseBlob/Defs.lean').read_text()
challenge=D+'\nnamespace PairwiseBlobChallenge\n\nopen PairwiseBlob\n\n'
solution='module\n\npublic import PairwiseBlob.Main\n\n@[expose] public section\n\nnamespace PairwiseBlobChallenge\n\nopen PairwiseBlob\n\n'
for name,header,module in targets:
    challenge+=header+' := by\n  sorry\n\n'
    args=' '.join(f'({a} := {a})' for a in binders(header))
    solution+=header+' := by\n  exact PairwiseBlob.'+name+(' '+args if args else '')+'\n\n'
challenge+='end PairwiseBlobChallenge\n';solution+='end PairwiseBlobChallenge\n'
(L/'palomar/PairwiseBlob/Challenge.lean').write_text(challenge)
(L/'palomar/PairwiseBlob/Solution.lean').write_text(solution)
config={'challenge_module':'PairwiseBlob.Challenge','solution_module':'PairwiseBlob.Solution',
 'theorem_names':['PairwiseBlobChallenge.'+x[0] for x in targets], 'definition_names':[],
 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(L/'palomar/PairwiseBlob/comparator.json').write_text(json.dumps(config,indent=2)+'\n')
(P/'checks/targets.json').write_text(json.dumps([{'theorem':n,'module':'PairwiseBlob.'+m,'binders':binders(h)} for n,h,m in targets],indent=2)+'\n')
# Update this package's audit. Its traversal was adapted from the named reference layout;
# regeneration has no dependency on another question directory.
R=L/'scripts/Audit.lean'
s=R.read_text();b=s.index('/-!\n# Axiom and dependency audit')
header='module\n\npublic meta import Lean.Elab.Command\npublic meta import Lean.DocString\n'
header+='-- Adapted from fischer2025-perfect.3-fixing-taxon-extremum (Apache-2.0).\n'
header+='-- Modified for this project; all substantive modules and Solution are imported.\n'
s=header+'\n'.join('import all PairwiseBlob.'+n for n in ['Defs','Graph','Algebra','Main','Solution'])+'\n\n'+s[b:]
a=s.index('meta def paperResults');b=s.index('\n\n',a)
s=s[:a]+'meta def paperResults : List (String × Name) :=\n  ['+',\n   '.join(f'("{n}", ``PairwiseBlob.{n})' for n,_,_ in targets)+']'+s[b:]
a=s.index('meta def solutionResults');b=s.index('\n\n',a)
s=s[:a]+'meta def solutionResults : List Name :=\n  ['+',\n   '.join('``PairwiseBlobChallenge.'+n for n,_,_ in targets)+']'+s[b:]
s=s.replace('FixingExtremum','PairwiseBlob')
(L/'scripts/Audit.lean').write_text(s)
print(f'Generated {len(targets)} targets; no Lean execution.')
