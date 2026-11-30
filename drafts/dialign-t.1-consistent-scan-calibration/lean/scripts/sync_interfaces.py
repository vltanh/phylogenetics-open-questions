#!/usr/bin/env python3
"""Independent model + exact theorem interfaces; source only, never invokes Lean."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'ConsistentScan';OUT=ROOT/'palomar/ConsistentScan'
FILES=['Geometry','Marginal','Calibration','Distribution','Columns','Source','Hardness','Main']
TARGETS=[
 ('Geometry','gapCount_ofGapCounts','f hf j'),
 ('Geometry','rowPlacement_card','b slack'),
 ('Geometry','rowEmbedding_injective','ℓ hℓ'),
 ('Marginal','marginal_injective','ι p hp h'),
 ('Calibration','tail_superuniform','w hw score a ha'),
 ('Distribution','coefficient_convolution','p q n'),
 ('Distribution','integer_tail_from_coefficients','w score B t hB'),
 ('Distribution','bucket_elimination_step','B a₀ f hout'),
 ('Columns','graphPGF_columns','col left right hc p σ'),
 ('Source','place_injective','L'),
 ('Source','fragment_placement','f g t'),
 ('Source','consistency_placed','fs H g r s t hst'),
 ('Source','source_tail_marginal','L p hp score g t'),
 ('Source','source_first_moment','L p hp score t'),
 ('Source','source_scan_bound_clipped','L p hp hn score t'),
 ('Source','sourcePGF_columns','L fs H p σ'),
 ('Source','source_score_shift','fs σ m hm x'),
 ('Source','source_shifted_tail','L p fs σ m hm t'),
 ('Hardness','singleton_placement_count','n'),
 ('Hardness','singleton_fragment_edges','E hne'),
 ('Hardness','singleton_source_score','E hne x'),
 ('Hardness','singleton_full_sequence_tail','E hne g t'),
 ('Hardness','singleton_tail_count','E hne t'),
 ('Hardness','powers_from_tail_counts','score m hb'),
 ('Hardness','literal_source_potts','E hne'),
 ('Main','calibrated_source_catalogue','n L hlen p hp hn score prior hprior htotal a ha ha1'),
 ('Main','sequence_mass_one','n p hp'),
]
SUPPORT={'Geometry':{'prefix_zero','prefix_full','prefix_mono','prefix_le_total','prefix_step',
                   'gapCount_total','sitePosition_lt','sitePosition_block_order','sitePosition_injective',
                   'rowEmbedding_offset','rowEmbedding_consecutive','rowEmbedding_block_order'},
         'Source':{'consistency_edges'}}
DECL=re.compile(r'^(?:@\[[^\n]+\]\s*)?(?:(?:noncomputable )?(def|abbrev|structure|instance)|theorem)\s+([\w.]+)',re.M)
BOUNDARY=re.compile(r'^(?:@\[[^\n]+\]\s*)?(?:(?:noncomputable )?(?:def|abbrev|structure|instance)|theorem|variable|end)\b',re.M)
def get(f):return (LIB/(f+'.lean')).read_text()
def declarations(f):
 s=get(f);out={}
 for m in DECL.finditer(s):
  n=BOUNDARY.search(s,m.end());end=n.start() if n else len(s)
  text=s[m.start():end].rstrip()
  # A documentation comment immediately before the next declaration is not part of this one.
  trail=text.rfind('\n/--')
  if trail>=0 and text[trail:].rstrip().endswith('-/'):
   text=text[:trail].rstrip()
  out[m.group(2)]=(m.group(1) or 'theorem',text+'\n')
 return out
def variables(f):return '\n'.join(m.group(0) for m in re.finditer(r'^variable\b[^\n]*(?:\n[ \t]+[^\n]+)*',get(f),re.M))+'\n'
def model():
 out='import Mathlib\n\n/-! Independent canonical model with only definition-construction helpers. -/\nnamespace ConsistentScan\nopen scoped BigOperators Classical\nnoncomputable section\n'
 for f in FILES:
  out+='\nsection\n'+variables(f)+'\n'
  for name,(kind,decl) in declarations(f).items():
   if kind!='theorem' or name in SUPPORT.get(f,set()):out+=decl+'\n'
  out+='end\n'
 return out+'\nend\nend ConsistentScan\n'
def interfaces():
 suffix='\nnamespace ConsistentScanChallenge\nopen ConsistentScan\nopen scoped BigOperators Classical\nnoncomputable section\n'
 challenge=model()+suffix
 solution='import ConsistentScan.Main\n\n/-! Identical target statements, without importing admitted challenges. -/\n'+suffix
 for f in FILES:
  ts=[t for t in TARGETS if t[0]==f]
  if not ts:continue
  pre='\nsection\n'+variables(f)+'\n';challenge+=pre;solution+=pre
  for _,name,args in ts:
   decl=declarations(f)[name][1]
   header=decl[:decl.index(' :=')]
   challenge+=header+' := by\n  sorry\n\n'
   solution+=header+' := by\n  exact ConsistentScan.'+name+(' '+args if args else '')+'\n\n'
  challenge+='end\n';solution+='end\n'
 challenge+='\nend\nend ConsistentScanChallenge\n';solution+='\nend\nend ConsistentScanChallenge\n'
 config={'challenge_module':'ConsistentScan.Challenge','solution_module':'ConsistentScan.Solution',
  'theorem_names':['ConsistentScanChallenge.'+n for _,n,_ in TARGETS],
  'definition_names':['ConsistentScan.'+n for f in FILES for n,(k,_) in declarations(f).items() if k in {'def','abbrev'}],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
 return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(config,indent=2)+'\n'}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
 OUT.mkdir(parents=True,exist_ok=True)
 for name,content in interfaces().items():
  target=OUT/name
  if a.check:assert target.read_text()==content,f'{name} differs from canonical definitions/statements'
  else:target.write_text(content)
 print(f'{len(TARGETS)} independent theorem interfaces '+('match' if a.check else 'written'))
