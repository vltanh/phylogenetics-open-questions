"""Synchronize independent Challenge definitions and exact target headers."""
from pathlib import Path
import json,re,sys
ROOT=Path(__file__).resolve().parents[1]
NAMES=['quartet_count','score_le_fifteen','arbitrary_score_gap_lower','literal_gap_table',
 'kingman_history_counts','kingman_history_totals','root_histories_exhaustive',
 'protected_mass_zero','protected_mass_one','protected_gain_zero','protected_gain_one',
 'selected_survival_range','selected_gain','positive_survival_factorization','finite_positive_branches',
 'finite_gain_bound','deterministic_finite_gap','deterministic_protected_gap',
 'unequal_marginals_witness','finite_model_witness_zero','finite_model_witness_one','positive_gap_stable']
text=(ROOT/'SizeContraction/Main.lean').read_text()
headers={m.group(1):m.group(0).split(':= by')[0].rstrip()
 for m in re.finditer(r'^theorem\s+(\w+)\b[\s\S]*?:= by',text,re.M)}
defs=(ROOT/'SizeContraction/Defs.lean').read_text()
challenge=defs+'\nnamespace SizeContractionChallenge\nopen SizeContraction\n\n'+ '\n\n'.join(headers[n]+' := by\n  sorry' for n in NAMES)+'\n\nend SizeContractionChallenge\n'
solution='import SizeContraction.Main\n\nnamespace SizeContractionChallenge\nopen SizeContraction\n\n'+ '\n\n'.join(headers[n]+' := by\n  apply SizeContraction.'+n+' <;> assumption' for n in NAMES)+'\n\nend SizeContractionChallenge\n'
config={'challenge_module':'SizeContraction.Challenge','solution_module':'SizeContraction.Solution',
 'theorem_names':['SizeContractionChallenge.'+n for n in NAMES],'definition_names':[],
 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
outputs={'palomar/SizeContraction/Challenge.lean':challenge,'palomar/SizeContraction/Solution.lean':solution,
 'palomar/SizeContraction/comparator.json':json.dumps(config,indent=2)+'\n'}
for rel,value in outputs.items():
 p=ROOT/rel
 if '--check' in sys.argv:
  assert p.read_text()==value, 'stale '+str(p)
 else:p.write_text(value)
if '--check' in sys.argv:
 for p in ROOT.rglob('*.lean'):
  if p.name=='Challenge.lean':continue
  # Ignore prose comments; prohibit executable proof escapes/admissions.
  s=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
  s=re.sub(r'--[^\n]*','',s)
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s),p
 print(json.dumps({'targets':len(NAMES),'definitions':'identical','headers':'identical','proof_holes':0}))
