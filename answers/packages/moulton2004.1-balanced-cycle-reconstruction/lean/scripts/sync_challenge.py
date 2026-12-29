#!/usr/bin/env python3
"""Regenerate or verify standalone definitions and byte-identical target headers.
This is a source correspondence check, not a Lean kernel check.
"""
from pathlib import Path
import argparse, json, re
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Routing.lean','route_realizes','g t ht hg'),
 ('Main.lean','balanced_cover_cut_lower','g t ht C hb hv he hz'),
 ('Main.lean','score_edge_expansion','E C'),
 ('Main.lean','balanced_cycle_reconstruction','g t ht hw hg'),
 ('StabilityTree.lean','flow_le_routed_pair','g t ht hw hg ha'),
 ('StabilityTree.lean','tree_stability','g t u ht hu hwt hwu hg hp hn δ hδ hclose'),
]

def generate():
 defs=(ROOT/'BalancedCycles/Defs.lean').read_text().rstrip()
 pre='\n\nnamespace BalancedCyclesChallenge\n\nopen BalancedCycles\nopen scoped BigOperators\n\nvariable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]\n\n'
 challenge=defs+pre
 solution='import BalancedCycles.StabilityTree\n'+pre
 names=[]
 for file,name,args in TARGETS:
  text=(ROOT/'BalancedCycles'/file).read_text()
  m=re.search(r'^theorem '+re.escape(name)+r'\b',text,re.M)
  if not m: raise ValueError(f'Missing {name}')
  end=text.index(' := by',m.start())
  head=re.sub(r'(?<![.\w])Tree\b', 'BalancedCycles.Tree', text[m.start():end])
  challenge+=head+' := by\n  sorry\n\n'
  solution+=head+' := by\n  exact BalancedCycles.'+name+' '+args+'\n\n'
  names.append('BalancedCyclesChallenge.'+name)
 challenge+='end BalancedCyclesChallenge\n';solution+='end BalancedCyclesChallenge\n'
 comparator=dict(challenge_module='BalancedCycles.Challenge',solution_module='BalancedCycles.Solution',
   theorem_names=names,definition_names=[],permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True)
 return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(comparator,indent=2)+'\n'}

def main():
 args=argparse.ArgumentParser();args.add_argument('--check',action='store_true');ns=args.parse_args()
 for name,data in generate().items():
  dest=ROOT/'palomar/BalancedCycles'/name
  if ns.check:
   if not dest.exists() or dest.read_text()!=data: raise SystemExit('Out of sync: '+str(dest))
  else: dest.write_text(data)
 for path in sorted((ROOT/'BalancedCycles').glob('*.lean'))+[ROOT/'palomar/BalancedCycles/Solution.lean']:
  s=path.read_text()
  if re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M):
   raise SystemExit('Unexpected proof admission/axiom marker: '+str(path))
 print(f'{len(TARGETS)} exact target headers and canonical definitions match; proof-source scan passed.')
if __name__=='__main__':main()
