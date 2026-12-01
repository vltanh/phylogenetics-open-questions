#!/usr/bin/env python3
"""Copy shared definitions and exact theorem statements; --check makes no writes."""
from pathlib import Path
import argparse
import re

root = Path(__file__).resolve().parents[1]
targets = [
 ('Integral','pairIntegral_formula','a b'),
 ('Main','expectedDistance_formula','length shape w hw'),
 ('Main','midpoint_correction','length shape w'),
 ('Main','contribution_nonnegative','b m hb hm ht'),
 ('Main','midpoint_error_bound','length shape w h hh hl hm ht'),
 ('Main','normalized_error_bound','length shape w h L hh hL hl hm ht'),
 ('Main','single_segment_exact','length'),
]
intro='\nopen scoped BigOperators\nopen ContinuousEDPL\nnamespace ContinuousEDPLChallenge\n\nvariable {E I : Type*} [Fintype E] [Fintype I]\n\n'
challenge = (root/'ContinuousEDPL/Defs.lean').read_text() + intro
solution = 'import ContinuousEDPL.Main\n' + intro
for module,name,args in targets:
 text = (root/f'ContinuousEDPL/{module}.lean').read_text()
 match = re.search(r'(?m)^(?:lemma|theorem) '+name+r'\b[\s\S]*? := by',text)
 if not match:raise RuntimeError('statement not found: '+name)
 stmt = match[0][:-len(' := by')]
 challenge += stmt+' := by\n  sorry\n\n'
 solution += stmt+' := by\n  exact ContinuousEDPL.'+name+' '+args+'\n\n'
challenge+='end ContinuousEDPLChallenge\n'
solution+='end ContinuousEDPLChallenge\n'
check=argparse.ArgumentParser();check.add_argument('--check',action='store_true');args=check.parse_args()
for name,text in [('Challenge.lean',challenge),('Solution.lean',solution)]:
 path=root/'palomar/ContinuousEDPL'/name
 if args.check:
  if not path.exists() or path.read_text()!=text:raise SystemExit(name+' is out of sync')
 else:path.write_text(text)
print('Challenge definitions and statements, and Solution statements, match library source.')
