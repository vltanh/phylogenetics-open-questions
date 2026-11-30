#!/usr/bin/env python3
"""Replay exact definitions/proofs into independent modules; --check is read only."""
from pathlib import Path
import re,sys,json
root=Path(__file__).resolve().parents[1]
defs=(root/'PosteriorMask/Defs.lean').read_text()
main=(root/'PosteriorMask/Main.lean').read_text()
body=main.split('namespace PosteriorMask\n',1)[1].rsplit('\nend PosteriorMask',1)[0]
entries=list(re.finditer(r'^(?:@\[[^\n]+\]\s+)?theorem\s+(\w+)\s',body,re.M))
targets=[]
for i,m in enumerate(entries):
    end=entries[i+1].start() if i+1<len(entries) else len(body)
    chunk=body[m.start():end]
    signature=chunk.split(':= by',1)[0].strip()
    targets.append((m.group(1),signature))
base=defs.rsplit('\nend PosteriorMask',1)[0].replace('namespace PosteriorMask','namespace PosteriorMaskChallenge')
challenge=base+'\n\n'+'\n\n'.join(s+' := by\n  sorry' for _,s in targets)+'\n\nend PosteriorMaskChallenge\n'
solution=base+'\n\n'+body+'\n\nend PosteriorMaskChallenge\n'
config={'challenge_module':'PosteriorMask.Challenge','solution_module':'PosteriorMask.Solution',
        'theorem_names':['PosteriorMaskChallenge.'+n for n,_ in targets],
        'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
outputs={'palomar/PosteriorMask/Challenge.lean':challenge,
         'palomar/PosteriorMask/Solution.lean':solution,
         'palomar/PosteriorMask/comparator.json':json.dumps(config,indent=2)+'\n',
         'scripts/Audit.lean':'import PosteriorMask.Main\n\n'+'\n'.join('#print axioms PosteriorMask.'+n for n,_ in targets)+'\n'}
for rel,data in outputs.items():
    p=root/rel
    if '--check' in sys.argv:
        assert p.read_text()==data,rel+' is stale'
    else:
        p.write_text(data)
for rel in ['PosteriorMask/Defs.lean','PosteriorMask/Main.lean','palomar/PosteriorMask/Solution.lean']:
    text=(root/rel).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),rel
print(f'{len(targets)} independent targets; definitions, signatures, and proof replay synchronized; static scan passed')
