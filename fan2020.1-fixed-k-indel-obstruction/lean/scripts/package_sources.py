#!/usr/bin/env python3
"""Generate standalone finite-core Challenge and matching Solution, without running Lean."""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'Probability':['mass_nonneg','mass_mono','tail_mass_mul_le','tail_mass_le','good_intersection','mixture_lower','finite_square_jensen','centered_jensen','vector_centered_jensen','extracted_le','extracted_nonneg','residual_nonneg'],
 'Binomial':['fairBinomial_nonneg','fairBinomial_normalized','fairBinomial_mode','fairBinomial_ratio','window_mass_le_mode','log_one_sub_lower','product_one_sub_lower','coinKernel_lower'],
 'Main':['finite_smoothing','box_overlap','test_pointwise','testing_error_sum','mixture_overlap_lower','common_product','scale_cancellation']}
ARGS={
'mass_nonneg':'s p hp','mass_mono':'hst hp',
 'tail_mass_mul_le':'s bad p g a hbad hp hg hlarge',
 'tail_mass_le':'s bad p g a M ha hbad hp hg hlarge hM',
 'good_intersection':'s u v p hu hv hp hs hU hV',
 'mixture_lower':'s good p k c hgood hp hk hlocal',
 'finite_square_jensen':'t q x hq h1','centered_jensen':'t q x u hq h1',
 'vector_centered_jensen':'t q x u hq h1',
 'extracted_le':'atom p α η hα hp hatom hbudget x',
 'extracted_nonneg':'atom α hα x',
 'residual_nonneg':'atom p α η hα hp hatom hbudget x',
 'fairBinomial_nonneg':'n k','fairBinomial_normalized':'n',
 'fairBinomial_mode':'n k','fairBinomial_ratio':'n k','window_mass_le_mode':'n t',
 'log_one_sub_lower':'h0 hhalf','product_one_sub_lower':'t x hx0 hxhalf',
 'coinKernel_lower':'n r c hc hlocal',
 'finite_smoothing':'s u v p n r c hu hv hp hs hU hV hc hlocal',
 'box_overlap':'s p q a hp hq','test_pointwise':'ht0 ht1',
 'testing_error_sum':'s p q t ht0 ht1',
 'mixture_overlap_lower':'t w a b δ hw ha hb',
 'common_product':'t p q r hr0 hrp hrq','scale_cancellation':'hN'}
defs=(ROOT/'IndelSpectra/Defs.lean').read_text()
defs=defs[defs.index('namespace IndelSpectra'):]
defs=defs[:defs.rindex('end\nend IndelSpectra')]
defs=defs.replace('namespace IndelSpectra','namespace IndelSpectraChallenge',1)
defs += '\nvariable {Ω : Type*} [DecidableEq Ω]\n\n'
ch='import Mathlib\n\n'+defs
sol='import IndelSpectra.Main\n\n'+defs
names=[]
for mod, targets in TARGETS.items():
 text=(ROOT/f'IndelSpectra/{mod}.lean').read_text()
 for name in targets:
  start=text.index('theorem '+name)
  finish=text.index(':= by',start)
  signature=text[start:finish].rstrip()
  ch += signature+' := by\n  sorry\n\n'
  sol += signature+' := by\n  exact IndelSpectra.'+name+' '+ARGS[name]+'\n\n'
  names.append('IndelSpectraChallenge.'+name)
walk=(ROOT/'IndelSpectra/WordWalk.lean').read_text()
walk=walk[walk.index('namespace IndelSpectra')+len('namespace IndelSpectra'):]
walk=walk[:walk.rindex('end IndelSpectra')]
decls=list(re.finditer(r'^(?:theorem|def|structure|namespace|end)\b',walk,re.M))
chunks=[]; cursor=0
for ix,decl in enumerate(decls):
 if not walk[decl.start():].startswith('theorem '): continue
 finish=decls[ix+1].start() if ix+1<len(decls) else len(walk)
 part=walk[decl.start():finish]
 name=re.match(r'theorem\s+(\w+)',part).group(1)
 proof=part.index(':= by')
 chunks.append(walk[cursor:decl.start()])
 chunks.append(part[:proof]+':= by\n  sorry\n\n')
 cursor=finish
 names.append('IndelSpectraChallenge.'+name)
chunks.append(walk[cursor:])
ch+='\n'+''.join(chunks)
sol+='\n'+walk
ch+='end\nend IndelSpectraChallenge\n'
sol+='end\nend IndelSpectraChallenge\n'
DEST=ROOT/'palomar/IndelSpectra'; DEST.mkdir(parents=True,exist_ok=True)
(DEST/'Challenge.lean').write_text(ch)
(DEST/'Solution.lean').write_text(sol)
(DEST/'comparator.json').write_text(json.dumps({'challenge_module':'IndelSpectra.Challenge','solution_module':'IndelSpectra.Solution','theorem_names':names,'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True},indent=2)+'\n')
(ROOT/'scripts/Audit.lean').write_text('import IndelSpectra.Main\n\n'+''.join('#print axioms '+n.replace('IndelSpectraChallenge.','IndelSpectra.')+'\n' for n in names))
print(f'Generated {len(names)} independent finite-core targets.')
