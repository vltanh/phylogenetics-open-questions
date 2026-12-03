#!/usr/bin/env python3
from pathlib import Path
import json,re
BASE=Path(__file__).resolve().parents[1]
TARGETS=[
 ('four_factor','Model','s p i j','Lemma 5, path factorization'),
 ('peak_support','Algebra','hw hw\' hx hy h0 h1','Lemma 4, peak support'),
 ('score_factor','Algebra','w x y u v','Lemma 5, score identity'),
 ('matching_of_score','Algebra','hw hw\' hx hy hu hv hL0 hL1 hR0 hR1 hs','Lemma 5, matching'),
 ('wrong_quartet','Algebra','hs ha hst hu he','Lemma 6'),
 ('crossed_quartets','Model','p','Equations (7) and (8)'),
 ('crossed_certificate_impossible','Model','hw hw\' hp hq hcp hcq','Theorem 1'),
 ('source_certificate','Algebra','w bx ax byLeft ay bu au bv av zx zy hw hw\' hax hay hau hav hzxL hzyL hzxR hzyR','Proposition 7'),
 ('perturbation_stability','Algebra','hm hL hR h00 h01 h10 h11 hz','Theorem 3'),
 ('central_positive','Central','s hd','Theorem 2, admissibility'),
 ('central_moments','Central','s hd','Theorem 2, concrete model formulas'),
 ('central_certificate','Central','w a b u v h a\' b\' u\' v\' h\' hw hw\' hd hd\'','Theorem 2')]

def header(name,module):
 text=(BASE/'ClockMixture'/f'{module}.lean').read_text()
 m=re.search(r'\btheorem '+re.escape(name)+r'\b[\s\S]*? := by',text)
 if not m:raise ValueError(name)
 return m.group(0)[:-len(' := by')]

def sync():
 d=BASE/'palomar/ClockMixture';d.mkdir(parents=True,exist_ok=True)
 defs=(BASE/'ClockMixture/Defs.lean').read_text()
 ch=defs+'\nnamespace ClockMixtureChallenge\nopen ClockMixture\n\n'
 so='import ClockMixture.Main\n\nnamespace ClockMixtureChallenge\nopen ClockMixture\n\n'
 for name,module,args,source in TARGETS:
  h=header(name,module)
  ch+=f'/-- {source}. Intentional challenge hole. -/\n{h} := by\n  sorry\n\n'
  so+=f'/-- {source}. Source-reviewed uncompiled proof draft. -/\n{h} := by\n  exact ClockMixture.{name} {args}\n\n'
 ch+='end ClockMixtureChallenge\n';so+='end ClockMixtureChallenge\n'
 (d/'Challenge.lean').write_text(ch);(d/'Solution.lean').write_text(so)
 config={'challenge_module':'ClockMixture.Challenge','solution_module':'ClockMixture.Solution',
  'theorem_names':['ClockMixtureChallenge.'+x[0] for x in TARGETS],
  'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
 (d/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
 (BASE/'scripts/Audit.lean').write_text('import ClockMixture.Main\n'+''.join('#print axioms ClockMixture.'+x[0]+'\n' for x in TARGETS))
if __name__=='__main__':sync()
