#!/usr/bin/env python3
"""Copy independent definitions and exact theorem signatures; --check verifies bytes."""
from pathlib import Path
import json, re, sys
P=Path(__file__).resolve().parents[1]
NS='RefinementTrap'
proof_args={
'alignment_count':'','neighborhood_count':'','neighborhood_pattern_count':'',
'reversed_neighborhood_patterns':'','competitors_reachable':'','classify_successor':'','classify_all':'','basin_pattern':'','finite_witnesses':'',
'strictTrap_iff_cone':'w','nondecreasing_stays':'hc ha hp hm hs',
'every_trace_stays':'hc trace h0 hp hm hs','conventional_score_identity':'w g a',
'conventional_comparison':'w g a b','family_competitor_scores':'u v k','family_named_scores':'u v k',
'family_cone':'u v k hu huv hvu hk','family_global_optimum':'u v k hu huv hvu hk',
'exit_barrier':'u v k hu huv hk ha hp hm hb','barrier_attained':'u v k',
'half_bound':'hc','every_ratio':'r hr hr1','global_formula':'hc','robust_ball':'w hw',
'robust_radius_sharp':'','concrete_counterexample':''}
defs=(P/NS/'Defs.lean').read_text()
body=defs.split(f'namespace {NS}\n',1)[1].rsplit(f'end {NS}',1)[0]
heads=[]
for filename in ('Finite.lean','Main.lean'):
 text=(P/NS/filename).read_text()
 for m in re.finditer(r'^theorem (\w+)\b(.*?) := by\b',text,re.M|re.S):
  name=m.group(1)
  assert name in proof_args,name
  heads.append((name,'theorem '+name+m.group(2)))
assert set(n for n,_ in heads)==set(proof_args)
challenge='import Mathlib\n\nnamespace RefinementTrapChallenge\n'+body+'\n'
solution='import RefinementTrap.Main\n\nnamespace RefinementTrapChallenge\n'+body+'\n'
for name,head in heads:
 challenge+=head+' := by\n  sorry\n\n'
 solution+=head+' := by\n  exact RefinementTrap.'+name+(' '+proof_args[name] if proof_args[name] else '')+'\n\n'
challenge+='end RefinementTrapChallenge\n'
solution+='end RefinementTrapChallenge\n'
audit='import RefinementTrap.Main\n\n'+''.join('#print axioms RefinementTrap.'+name+'\n' for name,_ in heads)
config={'challenge_module':'RefinementTrap.Challenge','solution_module':'RefinementTrap.Solution',
 'theorem_names':['RefinementTrapChallenge.'+name for name,_ in heads],
 'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'], 'enable_nanoda':True}
outputs={P/'palomar'/NS/'Challenge.lean':challenge,P/'palomar'/NS/'Solution.lean':solution,
 P/'scripts'/'Audit.lean':audit,P/'palomar'/NS/'comparator.json':json.dumps(config,indent=2)+'\n'}
check='--check' in sys.argv
for path,data in outputs.items():
 if check: assert path.read_text()==data,f'Interface drift: {path}'
 else: path.write_text(data)
for path in (P/NS).glob('*.lean'):
 text=path.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',re.sub(r'/\-.*?\-/','',text,flags=re.S)),path
assert 'sorry' not in solution
print(json.dumps({'targets':len(heads),'definitions':'identical source bodies',
 'headers':'identical signatures','proofs':'source reviewed, uncompiled','mode':'check' if check else 'write'}))
