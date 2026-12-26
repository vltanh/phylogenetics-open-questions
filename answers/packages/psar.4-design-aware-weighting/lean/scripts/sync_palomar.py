#!/usr/bin/env python3
"""Generate a standalone Challenge and a proof-source-replay Solution."""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
defs=(ROOT/'PsarWeights/Defs.lean').read_text()
main=(ROOT/'PsarWeights/Main.lean').read_text()
ns='namespace PsarWeights\nnoncomputable section\n'
end='\nend\nend PsarWeights\n'
defbody=defs.split(ns,1)[1].rsplit(end,1)[0]
proofbody=main.split(ns,1)[1].rsplit(end,1)[0]
headers=[]
for m in re.finditer(r'^theorem (\w+)',proofbody,re.M):
    cut=proofbody.index(' := by',m.start())
    headers.append((m.group(1),proofbody[m.start():cut]))
head='import Mathlib\n\nopen scoped BigOperators\nopen Classical\n\nnamespace PsarWeightsChallenge\nnoncomputable section\n\n'
tail='\nend\nend PsarWeightsChallenge\n'
out=ROOT/'palomar/PsarWeights'
(out/'Challenge.lean').write_text(head+defbody+'\n\n'+'\n\n'.join(h+' := by\n  sorry' for _,h in headers)+tail)
(out/'Solution.lean').write_text(head+defbody+'\n\n'+proofbody+tail)
config={'challenge_module':'PsarWeights.Challenge','solution_module':'PsarWeights.Solution',
        'theorem_names':['PsarWeightsChallenge.'+n for n,_ in headers],'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(out/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
(ROOT/'scripts/Audit.lean').write_text('import PsarWeights.Main\n\n'+'\n'.join('#print axioms PsarWeights.'+n for n,_ in headers)+'\n')
print(f'Generated {len(headers)} standalone challenge/solution targets')
