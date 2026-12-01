#!/usr/bin/env python3
"""Regenerate standalone targets and wrappers from literal source headers."""
from pathlib import Path
import json
import re

root=Path(__file__).resolve().parents[2]
lib=root/'lean/ClockSearch'
pal=root/'lean/palomar/ClockSearch'
modules=['Cube','Compact','Projection','Interval','Search','Main']
paper={'Cube':'Section 2 and Lemma 2: clock coordinates, Lipschitz bounds and positivity',
       'Compact':'Lemma 2 and Lemma 4: compact closure, finite grids and depth',
       'Projection':'Lemma 1 and Section 3: projection and completion classes',
       'Interval':'Lemma 3: interval upper certificates',
       'Search':'Lemma 3, Lemma 4, Section 5 and Corollary 6: finite search and relative stopping',
       'Main':'Theorem 5: finite-positive epsilon-global clock likelihood'}


def named_binders(header,name):
    text=header[len('theorem '+name):]
    result=[];i=0
    closing={'(':')','{':'}','[':']'}
    while i<len(text):
        if text[i].isspace():i+=1;continue
        if text[i]==':':break
        opener=text[i]
        if opener not in closing:raise ValueError((name,text[i:i+80]))
        depth=1;j=i+1
        while depth:
            if text[j]==opener:depth+=1
            elif text[j]==closing[opener]:depth-=1
            j+=1
        block=text[i+1:j-1]
        if opener!='[':
            names=block.split(':',1)[0].split()
            result.extend(names)
        i=j
    return result


targets=[]
for module in modules:
    text=(lib/(module+'.lean')).read_text()
    for match in re.finditer(r'^theorem (\w+)\b[\s\S]*? := by',text,re.M):
        name=match.group(1)
        header=match.group(0).removesuffix(' := by')
        args=named_binders(header,name)
        targets.append({'name':name,'module':module,'header':header,
                        'named_arguments':args,'paper':paper[module]})
defs=(lib/'Defs.lean').read_text().split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
challenge='import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n'+defs+'-- END SHARED DEFINITIONS\n\n'
challenge+='namespace ClockSearchChallenge\nopen ClockSearch\nopen scoped BigOperators Classical\n\n'
solution='import ClockSearch.Main\n\nnoncomputable section\nopen scoped BigOperators Classical\nnamespace ClockSearchChallenge\nopen ClockSearch\n\n'
for target in targets:
    challenge+=target['header']+' := by\n  sorry\n\n'
    arguments=' '.join('('+arg+' := '+arg+')' for arg in target['named_arguments'])
    solution+=target['header']+' := by\n  exact ClockSearch.'+target['name']+' '+arguments+'\n\n'
challenge+='end ClockSearchChallenge\n'
solution+='end ClockSearchChallenge\n'
(pal/'Challenge.lean').write_text(challenge)
(pal/'Solution.lean').write_text(solution)
(root/'docs/targets.json').write_text(json.dumps(targets,ensure_ascii=False,indent=2)+'\n')
config={'challenge_module':'ClockSearch.Challenge','solution_module':'ClockSearch.Solution',
        'theorem_names':['ClockSearchChallenge.'+t['name'] for t in targets],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(pal/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
(root/'lean/scripts/Audit.lean').write_text('import ClockSearch.Solution\n\n'+
    '\n'.join('#print axioms ClockSearchChallenge.'+t['name'] for t in targets)+'\n')
print(f'Generated {len(targets)} exact statement targets; no Lean invocation.')
