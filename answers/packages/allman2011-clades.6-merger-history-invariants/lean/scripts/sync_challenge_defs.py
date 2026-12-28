#!/usr/bin/env python3
"""Generate/check canonical definitions and exact submission target headers."""
from pathlib import Path
import re,json,argparse
P=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
defs=(P/'CladeHistories/Defs.lean').read_text()
all_thms=[]
for module in ['Small','Kernel','Fan']:
    text=(P/f'CladeHistories/{module}.lean').read_text()
    for m in re.finditer(r'^\s*theorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by',text,re.M):
        name=m.group(1);header='theorem '+name+m.group(2).rstrip()
        # Parse only top-level theorem binders, never forall variables or type casts.
        rest=m.group(2).lstrip();params=[]
        while rest and rest[0] in '({[':
            opening=rest[0];closing={'(':')','{':'}','[':']'}[opening]
            depth=0;end=0
            for q,ch in enumerate(rest):
                if ch==opening:depth+=1
                elif ch==closing:
                    depth-=1
                    if depth==0:end=q;break
            content=rest[1:end]
            names=content.split(':',1)[0].strip().split()
            if all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*",n) for n in names):params.extend(names)
            rest=rest[end+1:].lstrip()
        all_thms.append((name,header,params,module))
challenge=defs+'\nnamespace CladeHistoriesChallenge\nopen CladeHistories\nopen scoped BigOperators\n\n'
solution='import CladeHistories.Main\n\nnamespace CladeHistoriesChallenge\nopen CladeHistories\nopen scoped BigOperators\n\n'
for name,header,params,module in all_thms:
    challenge+=header+' := by\n  sorry\n\n'
    solution+=header+' := by\n  exact CladeHistories.'+name+(' '+' '.join(params) if params else '')+'\n\n'
challenge+='end CladeHistoriesChallenge\n';solution+='end CladeHistoriesChallenge\n'
files={'palomar/CladeHistories/Challenge.lean':challenge,'palomar/CladeHistories/Solution.lean':solution}
for path,text in files.items():
    if args.check:assert (P/path).read_text()==text,path+' differs from canonical source'
    else:(P/path).write_text(text)
config={'challenge_module':'CladeHistories.Challenge','solution_module':'CladeHistories.Solution',
        'theorem_names':['CladeHistoriesChallenge.'+x[0] for x in all_thms],
        'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
path=P/'palomar/CladeHistories/comparator.json'
if args.check:assert json.loads(path.read_text())==config
else:path.write_text(json.dumps(config,indent=2)+'\n')
audit='import CladeHistories.Main\n\n'+''.join('#print axioms CladeHistories.'+x[0]+'\n' for x in all_thms)
if args.check:assert (P/'scripts/Audit.lean').read_text()==audit
else:(P/'scripts/Audit.lean').write_text(audit)
print(f'{len(all_thms)} exact target headers; definitions and comparator synchronized')
