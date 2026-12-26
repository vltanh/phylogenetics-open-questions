#!/usr/bin/env python3
"""Regenerate the independent statement file and exact-name solution aliases."""
from pathlib import Path
import re,json
ROOT=Path(__file__).resolve().parents[1]
DEFS=ROOT/'RatioObstruction'/'Defs.lean'
s=DEFS.read_text()
start=s.index('namespace RatioObstruction')
shared=s[start:]
TARGETS=[
 ('Seed','seed_deficit_nonneg','p q hp hq hH c'),
 ('Seed','seed_deficit_zero','p q hp hq hH c'),
 ('Seed','sharp_threshold','p q hp hq'),
 ('Clone','unique_ratio','ht ha hb h c hc'),
 ('Splits','compatible_family','t a b'),
 ('Splits','thin_family','t a b'),
 ('Splits','active_family','ht ha hb'),
 ('Splits','forced_agreement','S hS he'),
 ('Splits','every_order','n hn'),
 ('Arithmetic','pell_invariant','k'),
 ('Arithmetic','pell_growth','k'),
 ('Arithmetic','ratio_error','k'),
 ('Arithmetic','ratios_approach','ε hε'),
 ('Main','forced_fraction','t a b ht ha hb'),
 ('Main','pell_instances','k'),
 ('Main', 'decision_share', 'S V D h hD hS'),
 ('Main', 'color_energy', 'r s t gu bu gv bv hs'),
 ('Main', 'sibling_energy', 'a b z A B c'),
 ('Main', 'variance_budget', 'd V e h hv'),
 ('Main', 'sharp_certificate', 'r s a b gu bu gv bv t hs hp ha hb hu hv pu pv hcut'),
 ('Main', 'third_limit', 'k hk'),
]
headers=[]
for mod,name,args in TARGETS:
 text=(ROOT/'RatioObstruction'/f'{mod}.lean').read_text()
 m=re.search(r'^theorem '+name+r'\b',text,re.M)
 assert m,name
 end=text.index(':= by',m.end())
 headers.append((name,text[m.start():end].strip(),args))
dest=ROOT/'palomar'/'RatioObstruction'
challenge='module\npublic import Mathlib\n\n/-! Partial result for qmc.2.\nExact-ratio optimization is the explicit scope. The definitions below are copied\nverbatim from Defs.lean and import no project code. -/\n@[expose] public section\n\n-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n\nnamespace RatioObstructionChallenge\nopen RatioObstruction\n\n'
solution='module\npublic import RatioObstruction.Main\n\n/-! Exact statement aliases. This module does not import the Challenge. -/\npublic section\nnamespace RatioObstructionChallenge\nopen RatioObstruction\n\n'
for name,header,args in headers:
 challenge+=header+' := by\n  sorry\n\n'
 solution+=header+' := by\n  exact RatioObstruction.'+name+' '+args+'\n\n'
challenge+='end RatioObstructionChallenge\n'
solution+='end RatioObstructionChallenge\n'
(dest/'Challenge.lean').write_text(challenge)
(dest/'Solution.lean').write_text(solution)
config=dict(challenge_module='RatioObstruction.Challenge',solution_module='RatioObstruction.Solution',
 theorem_names=['RatioObstructionChallenge.'+name for _,name,_ in TARGETS],definition_names=[],
 permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True)
(dest/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
audit='module\npublic import RatioObstruction.Main\n\n'
for _,name,_ in TARGETS:audit+='#print axioms RatioObstruction.'+name+'\n'
(ROOT/'scripts'/'Audit.lean').write_text(audit)
print(f'Prepared {len(TARGETS)} exactly matched theorem statements.')
