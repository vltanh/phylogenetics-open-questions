#!/usr/bin/env python3
"""Build the independent Palomar statements from exact source declaration text."""
from pathlib import Path
import re, json
ROOT = Path(__file__).resolve().parents[1]
P = ROOT / 'palomar/MetricProjection'
HYPER_NAMES = ['witnessSequences','pairPatterns','pairValues','triplePatterns',
               'tripleValues','witnessPath','pairVector','ProjectionFeasible',
               'metricVector','hyperVector','HypermetricFeasible']

def qualify_hyper_refs(text):
    for name in HYPER_NAMES:
        text=re.sub(r'(?<![\w.])'+name+r'\b',
                    'MetricProjection.HyperWitness.'+name, text)
    return text

def hyper_def(file, name):
    text=decl(file, 'def', name)
    # Keep the declared name local, while pinning all referenced witness constants.
    head='def '+name
    return head+qualify_hyper_refs(text[len(head):])

def decl(file, kind, name):
    text=(ROOT / file).read_text()
    m=re.search(r'^'+kind+r' '+re.escape(name)+r'\b', text, re.M)
    if not m:raise ValueError((file,kind,name))
    tail=text[m.start():]
    q=re.search(r'\n(?=(?:/\*\*|/--|@\[|def |abbrev |theorem |instance |end |set_option ))',tail)
    return tail[:q.start() if q else len(tail)].rstrip()

shared=(ROOT/'MetricProjection/Defs.lean').read_text().split('namespace MetricProjection',1)[1]
shared='namespace MetricProjection'+shared.rstrip()+'\n'
extra=(ROOT/'MetricProjection/ReoptimizationDefs.lean').read_text().split('namespace MetricProjection',1)[1]
shared+='\nnamespace MetricProjection'+extra.rstrip()+'\n'
grid=(ROOT/'MetricProjection/Grid.lean').read_text().split('abbrev GridState',1)[1].split('\ninstance ',1)[0]
shared+='\nnamespace MetricProjection\n\nopen scoped BigOperators\n\nabbrev GridState'+grid.rstrip()+'\n\n'
shared+=decl('MetricProjection/GridBridge.lean','def','suffixRows')+'\n\n'
for name in ['witnessSequences','pairPatterns','pairValues','triplePatterns','tripleValues']:
    shared+=decl('MetricProjection/WitnessData.lean','def',name)+'\n\n'
for name in ['witnessPath','pairVector','ProjectionFeasible','plainVector','MetricFeasible','metricVector']:
    shared+=decl('MetricProjection/Witness.lean','def',name)+'\n\n'
shared+='end MetricProjection\n'
shared+='\nnamespace MetricProjection.HyperWitness\n\nopen scoped BigOperators\n\n'
for name in ['witnessSequences','pairPatterns','pairValues','triplePatterns','tripleValues']:
    shared+=hyper_def('MetricProjection/HypermetricData.lean',name)+'\n\n'
for name in ['witnessPath','pairVector','ProjectionFeasible','metricVector','hyperVector','HypermetricFeasible']:
    shared+=hyper_def('MetricProjection/HypermetricWitness.lean',name)+'\n\n'
shared+='end MetricProjection.HyperWitness\n'
# Preserve the source's Mathlib environment, including specialized finite-sum
# instances, without importing any of the mathematical result modules.
mathlib_imports=[]
for module in ['Defs','Main','Grid','WitnessData','Witness','Hypermetric',
               'HypermetricData','HypermetricWitness','ReoptimizationDefs',
               'Reoptimization','GridBridge','ColumnWitness']:
    for imported in re.findall(r'^public import (Mathlib\.[\w.]+)$',
                              (ROOT/'MetricProjection'/f'{module}.lean').read_text(), re.M):
        if imported not in mathlib_imports:
            mathlib_imports.append(imported)
imports='module\n\n'+''.join('public import '+name+'\n' for name in mathlib_imports)
imports+='\n@[expose] public section\n\n'
items=[
 ('Main','pairCost_metric','hδ A'),
 ('Main','certificate_bound','h hx hb'),
 ('Main','certificate_consistent','h hc step'),
 ('Main','maximum_consistent','C hne H₀ H₁ cost h'),
 ('Grid','potential_bound','hφ hA'),
 ('Witness','pair_optimal','p'),
 ('Witness','triple_optimal','p'),
 ('Witness','strict_witness',''),
 ('Hypermetric','unit_pairCost_hypermetric','b hb A'),
 ('Reoptimization','reoptimized_admissible','hδ hC k f S'),
 ('Reoptimization','reoptimized_empty','hδ hC k f'),
 ('Reoptimization','reoptimized_consistent','hδ hC k f c S'),
 ('Reoptimization','metric_columnClosed','hδ'),
 ('Reoptimization','hypermetric_columnClosed',''),
 ('GridBridge','aligns_iff_grid','S hL A'),
 ('GridBridge','metric_grid_consistent','hδ k f S hL s m hm'),
 ('GridBridge','hypermetric_grid_consistent','k f S hL s m hm'),
 ('ColumnWitness','column_witness_optimal',''),
 ('ColumnWitness','column_hypermetric_witness_optimal',''),
]
hyper_items=[
 ('HypermetricWitness','pair_optimal','p'),
 ('HypermetricWitness','triple_optimal','p'),
 ('HypermetricWitness','five_hypermetric_certificate','x h01 h02 h12 h13 h14 h034 h234 hp'),
 ('HypermetricWitness','unit_pathCost_integral','S s ms'),
 ('HypermetricWitness','strict_hypermetric_witness',''),
 ('HypermetricWitness','full_hypermetric_relaxation',''),
]
prefix='namespace MetricProjectionChallenge\n\nopen scoped BigOperators\n\nopen MetricProjection\n\nvariable {I J α R E V K : Type} [Fintype R] [Fintype E]\n\n'
challenge=imports+'-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n\n'+prefix
solution='module\n\npublic import MetricProjection.Witness\npublic import MetricProjection.HypermetricWitness\npublic import MetricProjection.ColumnWitness\n\n@[expose] public section\n\n'+prefix
for file,name,args in items:
    full=decl('MetricProjection/'+file+'.lean','theorem',name)
    signature=full.split(':= by',1)[0].rstrip()
    challenge+=signature+' := by\n  sorry\n\n'
    solution+=signature+' := by\n  exact MetricProjection.'+name+(' '+args if args else '')+'\n\n'
challenge+='end MetricProjectionChallenge\n'
solution+='end MetricProjectionChallenge\n'
hyper_prefix='\nnamespace MetricProjectionChallenge.HyperWitness\n\nopen scoped BigOperators\n\nopen MetricProjection (Alignment GridAlignment GridState Move zeroState pathCost unitScore PairMetric)\nopen MetricProjection.HyperWitness\n\n'
challenge+=hyper_prefix
solution+=hyper_prefix
for file,name,args in hyper_items:
    full=decl('MetricProjection/'+file+'.lean','theorem',name)
    signature=full.split(':= by',1)[0].rstrip()
    signature=qualify_hyper_refs(signature)
    challenge+=signature+' := by\n  sorry\n\n'
    solution+=signature+' := by\n  exact MetricProjection.HyperWitness.'+name+(' '+args if args else '')+'\n\n'
challenge+='end MetricProjectionChallenge.HyperWitness\n'
solution+='end MetricProjectionChallenge.HyperWitness\n'
P.mkdir(parents=True,exist_ok=True)
(P/'Challenge.lean').write_text(challenge)
(P/'Solution.lean').write_text(solution)
(P/'comparator.json').write_text(json.dumps({'challenge_module':'MetricProjection.Challenge','solution_module':'MetricProjection.Solution','theorem_names':['MetricProjectionChallenge.'+x[1] for x in items]+['MetricProjectionChallenge.HyperWitness.'+x[1] for x in hyper_items],'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True},indent=2)+'\n')
(ROOT/'scripts/Audit.lean').write_text('module\n\npublic import MetricProjection.Witness\npublic import MetricProjection.HypermetricWitness\npublic import MetricProjection.ColumnWitness\npublic import MetricProjection.Solution\n\n'+''.join('#print axioms MetricProjection.'+name+'\n' for _,name,_ in items)+''.join('#print axioms MetricProjection.HyperWitness.'+name+'\n' for _,name,_ in hyper_items))
print('Wrote Palomar Challenge, Solution, comparator and axiom audit.')
