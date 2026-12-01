#!/usr/bin/env python3
"""Generate or byte-check independent Challenge/Solution statements."""
from pathlib import Path
import argparse,json,re
root=Path(__file__).resolve().parents[1]
defs=(root/'PitchforkCorrection/Defs.lean').read_text()
main=(root/'PitchforkCorrection/Main.lean').read_text()
headers=re.findall(r'(?m)^theorem\s+(\w+)([\s\S]*?)\s*:= by',main)
args={'seven_edge_counts':'i','yhk_six_law':'k','pda_six_law':'k',
      'two_point_not_logconcave':'r hr0 hr1','yhk_not_logconcave':'',
      'pda_not_logconcave':'','exact_defects':'','mixture_not_logconcave':'a ha0 ha1'}
assert set(args)=={n for n,_ in headers}
body=defs.split('namespace PitchforkCorrection\n',1)[1].rsplit('\nend PitchforkCorrection',1)[0]
files={}
for kind,imp in [('Challenge','Mathlib'),('Solution','PitchforkCorrection.Main')]:
 text=f'import {imp}\n\nnamespace PitchforkCorrectionChallenge\n'+body+'\n\n'
 for name,header in headers:
  text+='theorem '+name+header+' := by\n'
  text+=('  sorry\n\n' if kind=='Challenge' else f'  exact PitchforkCorrection.{name} {args[name]}\n\n')
 text+='end PitchforkCorrectionChallenge\n'
 files[root/f'palomar/PitchforkCorrection/{kind}.lean']=text
config={'challenge_module':'PitchforkCorrection.Challenge','solution_module':'PitchforkCorrection.Solution',
 'theorem_names':['PitchforkCorrectionChallenge.'+n for n,_ in headers], 'definition_names':[],
 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
files[root/'palomar/PitchforkCorrection/comparator.json']=json.dumps(config,indent=2)+'\n'
files[root/'scripts/Audit.lean']='import PitchforkCorrection.Main\n\n'+''.join(
 '#print axioms PitchforkCorrection.'+n+'\n' for n,_ in headers)
check=argparse.ArgumentParser();check.add_argument('--check',action='store_true');check=check.parse_args()
for p,text in files.items():
 if check.check:
  assert p.read_text()==text,str(p)
 else:p.write_text(text)
print(f'{len(headers)} exact theorem headers and definition copies synchronized')
