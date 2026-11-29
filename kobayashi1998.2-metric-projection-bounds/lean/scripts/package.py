#!/usr/bin/env python3
"""Build the independent Palomar statements from exact source declaration text."""
from pathlib import Path
import re, json
ROOT = Path(__file__).resolve().parents[1]
P = ROOT / 'palomar/MetricProjection'

def decl(file, kind, name):
    text=(ROOT / file).read_text()
    m=re.search(r'^'+kind+r' '+re.escape(name)+r'\b', text, re.M)
    if not m:raise ValueError((file,kind,name))
    tail=text[m.start():]
    q=re.search(r'\n(?=(?:/\*\*|/--|@\[|def |abbrev |theorem |instance |end |set_option ))',tail)
    return tail[:q.start() if q else len(tail)].rstrip()

shared=(ROOT/'MetricProjection/Defs.lean').read_text().split('namespace MetricProjection',1)[1]
shared='namespace MetricProjection'+shared.rstrip()+'\n'
grid=(ROOT/'MetricProjection/Grid.lean').read_text().split('abbrev GridState',1)[1].split('\ninstance ',1)[0]
shared+='\nnamespace MetricProjection\n\nopen scoped BigOperators\n\nabbrev GridState'+grid.rstrip()+'\n\n'
for name in ['witnessSequences','pairPatterns','pairValues','triplePatterns','tripleValues']:
    shared+=decl('MetricProjection/WitnessData.lean','def',name)+'\n\n'
for name in ['witnessPath','pairVector','ProjectionFeasible','plainVector','MetricFeasible','metricVector']:
    shared+=decl('MetricProjection/Witness.lean','def',name)+'\n\n'
shared+='end MetricProjection\n'
imports=(ROOT/'MetricProjection/Defs.lean').read_text().split('@[expose] public section',1)[0]
imports+='public import Mathlib.Data.Fin.VecNotation\npublic import Mathlib.Data.Fintype.Pi\npublic import Mathlib.Data.Finset.Lattice.Fold\npublic import Mathlib.Algebra.BigOperators.Ring.Finset\n\n@[expose] public section\n\n'
items=[
 ('Main','pairCost_metric','hδ A'),
 ('Main','certificate_bound','h hx hb'),
 ('Main','certificate_consistent','h hc step'),
 ('Main','maximum_consistent','C hne H₀ H₁ cost h'),
 ('Grid','potential_bound','hφ hA'),
 ('Witness','pair_optimal','p'),
 ('Witness','triple_optimal','p'),
 ('Witness','strict_witness',''),
]
prefix='namespace MetricProjectionChallenge\n\nopen scoped BigOperators\n\nopen MetricProjection\n\nvariable {I J α R E V K : Type} [Fintype R] [Fintype E]\n\n'
challenge=imports+'-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n\n'+prefix
solution='module\n\npublic import MetricProjection.Witness\n\n@[expose] public section\n\n'+prefix
for file,name,args in items:
    full=decl('MetricProjection/'+file+'.lean','theorem',name)
    signature=full.split(':= by',1)[0].rstrip()
    challenge+=signature+' := by\n  sorry\n\n'
    solution+=signature+' := by\n  exact MetricProjection.'+name+(' '+args if args else '')+'\n\n'
challenge+='end MetricProjectionChallenge\n'
solution+='end MetricProjectionChallenge\n'
P.mkdir(parents=True,exist_ok=True)
(P/'Challenge.lean').write_text(challenge)
(P/'Solution.lean').write_text(solution)
(P/'comparator.json').write_text(json.dumps({'challenge_module':'MetricProjection.Challenge','solution_module':'MetricProjection.Solution','theorem_names':['MetricProjectionChallenge.'+x[1] for x in items],'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True},indent=2)+'\n')
(ROOT/'scripts/Audit.lean').write_text('module\n\npublic import MetricProjection.Witness\npublic import MetricProjection.Solution\n\n'+''.join('#print axioms MetricProjection.'+name+'\n' for _,name,_ in items))
print('Wrote Palomar Challenge, Solution, comparator and axiom audit.')
