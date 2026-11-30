#!/usr/bin/env python3
"""Generate/check literal Mathlib-only Challenge, matching Solution and Comparator.
This checks source agreement; it does not compile Lean or establish kernel validity.
"""
from pathlib import Path
import argparse,json,re
L=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
targets=json.loads((L/'scripts/targets.json').read_text())
def block(path,start,end):
    s=path.read_text();return s.split(start,1)[1].split(end,1)[0].strip()+'\n'
shared=block(L/'TwoCycleChains/Defs.lean','-- BEGIN SHARED DEFINITIONS','-- END SHARED DEFINITIONS')
extra=L/'TwoCycleChains/ArbitraryCount.lean'
if extra.exists() and '-- BEGIN ARBITRARY DEFINITIONS' in extra.read_text():
    shared+='\n'+block(extra,'-- BEGIN ARBITRARY DEFINITIONS','-- END ARBITRARY DEFINITIONS')
modules=list(dict.fromkeys(t[0] for t in targets))
headers=[]
for module,name,source in targets:
    s=(L/f'TwoCycleChains/{module}.lean').read_text()
    m=re.search(r'^theorem\s+'+re.escape(name)+r'\b',s,re.M)
    if not m:raise ValueError(name)
    e=re.search(r':=\s*by\b',s[m.start():])
    if not e:raise ValueError('No proof body '+name)
    headers.append(s[m.start():m.start()+e.start()].rstrip())
pre='module\n\npublic import Mathlib\n\n@[expose] public section\n\n'
challenge=pre+shared+'\nnamespace TwoCycleChainsChallenge\nopen TwoCycleChains\nopen scoped BigOperators\n\n'
solution='module\n\n'+''.join(f'public import TwoCycleChains.{m}\n' for m in modules)+'\n@[expose] public section\n\nnamespace TwoCycleChainsChallenge\nopen TwoCycleChains\nopen scoped BigOperators\n\n'
for (_,name,source),h in zip(targets,headers):
    challenge+=f'/-- {source}. Intentional independent challenge admission. -/\n'+h+' := by\n  sorry\n\n'
    solution+=f'/-- {source}. Source-reviewed; uncompiled. -/\n'+h+' := by\n  apply TwoCycleChains.'+name+' <;> assumption\n\n'
challenge+='end TwoCycleChainsChallenge\n';solution+='end TwoCycleChainsChallenge\n'
comparator={'challenge_module':'TwoCycleChains.Challenge','solution_module':'TwoCycleChains.Solution',
 'theorem_names':['TwoCycleChainsChallenge.'+x[1] for x in targets],
 'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
audit='module\n\npublic meta import Lean.Elab.Command\n'+''.join(f'import all TwoCycleChains.{m}\n' for m in ['Defs']+modules)+ 'import all TwoCycleChains.Solution\n\nopen Lean Elab Command\n\n'
audit+='meta def auditNames : List Name := [\n'+',\n'.join('  ``TwoCycleChains.'+x[1] for x in targets)+',\n'+',\n'.join('  ``TwoCycleChainsChallenge.'+x[1] for x in targets)+'\n]\n\n'
audit+='''elab "#audit" : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in auditNames do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    unless axs.all (fun a => allowed.contains a) do
      throwError m!"non-standard axioms for {n}: {axs}"

#audit
'''
files={'palomar/TwoCycleChains/Challenge.lean':challenge,'palomar/TwoCycleChains/Solution.lean':solution,
       'palomar/TwoCycleChains/comparator.json':json.dumps(comparator,indent=2)+'\n','scripts/Audit.lean':audit,
       'TwoCycleChains.lean':'module\n\n'+''.join(f'public import TwoCycleChains.{m}\n' for m in modules)}
for p,text in files.items():
    path=L/p
    if args.check:
        if not path.exists() or path.read_text()!=text:raise SystemExit('OUT OF SYNC: '+str(path))
    else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
for path in (L/'TwoCycleChains').glob('*.lean'):
    s=path.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe)\b',re.sub(r'/\-.*?\-/','',s,flags=re.S)):
        raise SystemExit('Unexpected proof admission or axiom in '+str(path))
assert challenge.count('\n')<=1000 and len(challenge.encode())<=100*1024
print(json.dumps({'targets':len(targets),'challenge_lines':challenge.count('\n'),
                  'challenge_bytes':len(challenge.encode()),'source_synchronized':True,
                  'lean_compiled':False},indent=2))
