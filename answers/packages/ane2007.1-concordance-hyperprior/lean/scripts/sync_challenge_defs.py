#!/usr/bin/env python3
"""Copy exact definitions and theorem signatures; --check makes no changes."""
from pathlib import Path
import json,re,sys
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'evidence_small_bounds':('Bounds','hv hm'),
 'evidence_large_bounds':('Bounds','hv hm'),
 'posterior_integrable_iff':('Propriety','hv hm h hh hn'),
 'normalizer_positive_iff':('Propriety','hv hm h hn hi'),
 'common_support_exponent_zero':('Main','m t p L hp hL hsupport'),
 'data_posterior_integrable_iff':('Main','m t d p L hp hL hm h hh hn'),
 'common_support_propriety':('Main','m t p L hp hL hsupport h hh hn'),
 'normalized_pairwise_concordance':('Main','a b ha hb'),
 'table_expansion':('Sampler','p j a'),
 'bernoulli_factor':('Sampler','a p j z ha hp'),
 'concordance_prior_mixture':('Sampler','a ha'),
 'concentration_conditional':('Sampler','c a v u k m'),
 'rate_conditional':('Sampler','c a v u k m'),
 'beta_conditional':('Sampler','c a v u k m'),
 'conditional_rates_positive':('Sampler','a v u ha hv hu hu1'),
}
defs=(ROOT/'ConcordanceAlpha/Defs.lean').read_text()
statements=[]
proofs=[]
for name,(module,args) in TARGETS.items():
    src=(ROOT/f'ConcordanceAlpha/{module}.lean').read_text()
    m=re.search(r'^theorem '+name+r'\b.*?:= by',src,re.S|re.M)
    assert m,name
    signature=m.group(0)
    statements.append(signature+'\n  sorry\n')
    proofs.append(signature+f'\n  exact ConcordanceAlpha.{name} {args}\n')
header='\nnamespace ConcordanceAlphaChallenge\n\nopen ConcordanceAlpha MeasureTheory Set\n\n'
files={
 ROOT/'palomar/ConcordanceAlpha/Challenge.lean':defs+header+'\n'.join(statements)+'\nend ConcordanceAlphaChallenge\n',
 ROOT/'palomar/ConcordanceAlpha/Solution.lean':'import ConcordanceAlpha.Main\n'+header+'\n'.join(proofs)+'\nend ConcordanceAlphaChallenge\n',
 ROOT/'scripts/Audit.lean':'import ConcordanceAlpha.Main\n\n'+'\n'.join('#print axioms ConcordanceAlpha.'+n for n in TARGETS)+'\n',
 ROOT/'palomar/ConcordanceAlpha/comparator.json':json.dumps({
  'challenge_module':'ConcordanceAlpha.Challenge',
  'solution_module':'ConcordanceAlpha.Solution',
  'theorem_names':['ConcordanceAlphaChallenge.'+n for n in TARGETS],
  'definition_names':[],
  'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True},indent=2)+'\n',
}
for path,content in files.items():
    if '--check' in sys.argv:
        assert path.read_text()==content, str(path)+' differs'
    else:path.write_text(content)
print(json.dumps({'standalone_definitions':'identical','theorem_signatures':len(TARGETS),'mode':'check' if '--check' in sys.argv else 'sync'}))
