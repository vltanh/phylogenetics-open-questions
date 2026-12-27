#!/usr/bin/env python3
"""Synchronize public theorem statements with the Lean library."""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
modules=['Excursion','Certificate','CoreGraph','Counting','Scaffold']+[f'Core{n}' for n in range(3,9)]
statements=[]
for module in modules:
    text=(ROOT/'NNINeighborhoods'/f'{module}.lean').read_text()
    for match in re.finditer(r'^theorem\s+(\w+)([\s\S]*?)\s*:=',text,re.M):
        name=match.group(1)
        statements.append((name,match.group(0)[:-2].rstrip(),module))
imports='import NNINeighborhoods.Defs\nimport NNINeighborhoods.CoreDefs\nimport NNINeighborhoods.ScaffoldDefs\n'+''.join(f'import NNINeighborhoods.Core{n}Data\n' for n in range(3,9))
context='\nopen NNINeighborhoods Polynomial\nnamespace NNINeighborhoodsChallenge\nvariable {E : Type*} [DecidableEq E]\nvariable {V : Type*} {R : V → V → Prop} {origin : V} {label : V → ℕ}\n\n'
folder=ROOT/'palomar'/'NNINeighborhoods';folder.mkdir(parents=True,exist_ok=True)
(folder/'Challenge.lean').write_text(imports+context+'\n\n'.join(h+' := by\n  sorry' for _,h,_ in statements)+'\n\nend NNINeighborhoodsChallenge\n')
def proof(n):
    if n == 'fixed_walk_forget':
        return 'exact NNINeighborhoods.fixed_walk_forget f shared w'
    return 'apply NNINeighborhoods.'+n+' <;> assumption'

(folder/'Solution.lean').write_text('import NNINeighborhoods.Main\n'+context+'\n\n'.join(h+' := by\n  '+proof(n) for n,h,_ in statements)+'\n\nend NNINeighborhoodsChallenge\n')
names=['NNINeighborhoodsChallenge.'+n for n,_,_ in statements]
(folder/'comparator.json').write_text(json.dumps({'challenge_module':'NNINeighborhoods.Challenge','solution_module':'NNINeighborhoods.Solution','theorem_names':names,'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True},indent=2)+'\n')
(ROOT/'scripts'/'Audit.lean').write_text('import NNINeighborhoods.Main\n'+''.join('#print axioms NNINeighborhoods.'+n+'\n' for n,_,_ in statements))
(ROOT/'scripts'/'targets.json').write_text(json.dumps([{'name':n,'module':m} for n,_,m in statements],indent=2)+'\n')
print('Challenge and solution signatures synchronized.')
