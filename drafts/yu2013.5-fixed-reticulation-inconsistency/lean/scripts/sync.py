#!/usr/bin/env python3
"""Generate independent Challenge/Solution definitions and exact target headers."""
from pathlib import Path
import re,json,sys
ROOT=Path(__file__).resolve().parents[1]
MODULES=['Networks','Probabilities','Risk','Main']
TARGETS=['network_properties','true_paths_complete','rival_paths_complete','histories_iff',
 'graph_scores_are_minima','graph_probability_alignment','geneProbability_nonnegative',
 'geneProbability_total','graph_expected_gap','graph_uniform_gap','graph_witness_gap',
 'witness_all_inheritance','size_penalty_cancels','witness_difference_law',
 'graph_recovery_bound','graph_recovery_tends_to_zero','exact_selector_bound']

ARGS={'true_paths_complete':'u v p','rival_paths_complete':'u v p',
 'histories_iff':'E hE i H','graph_scores_are_minima':'i',
 'geneProbability_nonnegative':'x y gamma hx0 hx1 hy0 hy1 hg0 hg1 i',
 'geneProbability_total':'x y gamma','graph_expected_gap':'x y gamma',
 'graph_uniform_gap':'x y gamma hx hy hg0 hg1','witness_all_inheritance':'gamma',
 'size_penalty_cancels':'x y gamma penalty','witness_difference_law':'j',
 'graph_recovery_bound':'m','exact_selector_bound':'m selected hselect'}

def declarations(text):
 lines=text.splitlines(keepends=True)
 starts=[i for i,l in enumerate(lines) if re.match(r'^(?:def|abbrev|structure|inductive|theorem|lemma)\s+',l)]
 for z,i in enumerate(starts):
  j=starts[z+1] if z+1<len(starts) else next((q for q in range(i+1,len(lines)) if lines[q].startswith('end NetworkMDC')),len(lines))
  chunk=''.join(lines[i:j]).strip()
  # Remove trailing docs / options belonging to the next declaration.
  chunk=re.split(r'\n/--|\n/-!|\nset_option',chunk)[0].strip()
  kind,name=re.match(r'^(\w+)\s+(\w+)',chunk).groups()
  yield kind,name,chunk

def render():
 ds=[];th={}
 for mod in MODULES:
  for kind,name,chunk in declarations((ROOT/'NetworkMDC'/f'{mod}.lean').read_text()):
   if kind in ['def','abbrev','structure','inductive']:ds.append(chunk)
   else:th[name]=chunk
 defs='\n\n'.join(ds)+'\n\n'
 challenge='import Mathlib\n\nopen scoped BigOperators\nnoncomputable section\nnamespace NetworkMDCChallenge\n\n'+defs
 solution='import NetworkMDC.Main\n\nopen scoped BigOperators\nnoncomputable section\nnamespace NetworkMDCChallenge\n\n'+defs
 headers={}
 for name in TARGETS:
  block=th[name]
  assert ':= by' in block,name
  header=block.split(':= by',1)[0].rstrip()
  headers[name]=header
  challenge+=header+' := by\n  sorry\n\n'
  solution+=header+' := by\n  exact NetworkMDC.'+name+(' '+ARGS[name] if name in ARGS else '')+'\n\n'
 challenge+='end NetworkMDCChallenge\n';solution+='end NetworkMDCChallenge\n'
 return challenge,solution,defs,headers

def main():
 c,s,d,h=render();dst=ROOT/'palomar'/'NetworkMDC';dst.mkdir(parents=True,exist_ok=True)
 objects={'Challenge.lean':c,'Solution.lean':s}
 if '--check' in sys.argv:
  for name,txt in objects.items():assert (dst/name).read_text()==txt,name
  print(f'{len(TARGETS)} exact headers and independent definition copies match')
 else:
  for name,txt in objects.items():(dst/name).write_text(txt)
  (dst/'comparator.json').write_text(json.dumps(dict(challenge_module='NetworkMDC.Challenge',solution_module='NetworkMDC.Solution',theorem_names=['NetworkMDCChallenge.'+t for t in TARGETS],definition_names=[],permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True),indent=2)+'\n')
  audit='import NetworkMDC.Main\n\n'+''.join('#print axioms NetworkMDC.'+t+'\n' for t in TARGETS)
  (ROOT/'scripts'/'Audit.lean').write_text(audit)
 print('No Lean compilation or comparator execution is performed by this script.')

if __name__=='__main__':main()
