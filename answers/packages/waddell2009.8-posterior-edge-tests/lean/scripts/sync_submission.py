#!/usr/bin/env python3
"""Generate independent Challenge/Solution copies from canonical finite definitions."""
from pathlib import Path
import json,re,sys
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'pattern_probability':'r j o',
 'posterior_root_formula':'r j o hD',
 'posterior_cell_bayes':'r j o i a b hD',
 'posterior_cell_expansion':'r d hD i a b',
 'pearson_reduction':'r d hr',
 'cubic_coefficient_formula':'r hD',
 'cubic_coefficient_negative':'r hr',
 'pearson_zero_iff_antipodal':'r d hr',
 'half_pearson_matrix':'d',
 'half_covariance_entries':'i k',
 'half_trace':'', 'half_second_trace':'','half_moment_mismatch':'',
 'half_cov_inverse':'','half_whitening':'d',
 'marginal_flip':'ends r x',
 'conditional_uniform':'q hq labels a',
 'tail_rank_bound':'score k',
 'exact_conditional_size':'q hq labels score k',
 'grouped_orientation_count':'n k',
 'grouped_orientation_total':'n',
 'likelihood_discards_orientation':'q d u',
 'paired_fit_optimal':'q d u hq hu sq su',
 'pair_fit_reconstruction':'q r hs h01 h02 h12',
 'positive_square_root_reconstruction':'a b c ha hb hc',
 'reconstructed_rates_interior':'a b c ha hb hc hva hvb hvc',
 'rational_evaluation':'r d hr',
}
def content(solution=False):
 defs=(ROOT/'PosteriorEdge/Defs.lean').read_text()
 defs=defs.replace('import Mathlib','import PosteriorEdge.Main' if solution else 'import Mathlib',1)
 defs=defs.replace('namespace PosteriorEdge','namespace PosteriorEdgeChallenge',1)
 defs=defs.rsplit('end PosteriorEdge',1)[0]
 sources='\n'.join((ROOT/f'PosteriorEdge/{m}.lean').read_text() for m in ['Core','Conditional','Rational'])
 declarations=[]
 for name,args in TARGETS.items():
  start=re.search(r'^theorem '+re.escape(name)+r'\b',sources,re.M).start()
  end=sources.index(':= by',start)
  header=sources[start:end]
  proof=f'by\n  exact PosteriorEdge.{name} {args}'.rstrip() if solution else 'by\n  sorry'
  declarations.append(header+':= '+proof+'\n')
 return defs+'\n'+'\n'.join(declarations)+'\nend PosteriorEdgeChallenge\n'

directory=ROOT/'palomar/PosteriorEdge'
if '--check' in sys.argv:
 for fn,sol in [('Challenge.lean',False),('Solution.lean',True)]:
  assert (directory/fn).read_text()==content(sol),f'Stale independent copy: {fn}'
 print(f'{len(TARGETS)} independent theorem signatures and all definitions match canonical sources.')
else:
 directory.mkdir(parents=True,exist_ok=True)
 (directory/'Challenge.lean').write_text(content(False))
 (directory/'Solution.lean').write_text(content(True))
 config={'challenge_module':'PosteriorEdge.Challenge','solution_module':'PosteriorEdge.Solution',
  'theorem_names':['PosteriorEdgeChallenge.'+name for name in TARGETS],
  'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True}
 (directory/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
 audit='import PosteriorEdge.Main\nimport PosteriorEdge.Solution\n\n'
 audit+='\n'.join('#print axioms PosteriorEdge.'+name for name in TARGETS)+'\n'
 audit+='\n'.join('#print axioms PosteriorEdgeChallenge.'+name for name in TARGETS)+'\n'
 (ROOT/'scripts/Audit.lean').write_text(audit)
 print(f'Generated {len(TARGETS)} independent Palomar targets.')
