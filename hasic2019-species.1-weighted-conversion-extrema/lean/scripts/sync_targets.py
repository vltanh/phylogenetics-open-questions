#!/usr/bin/env python3
"""Generate standalone exact statement targets; --check detects source drift."""
from pathlib import Path
import argparse
import json

ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Combinatorics','forced_cherries','R hS'),
 ('Combinatorics','doubled_duplication_bound','R hS hp'),
 ('Combinatorics','minimum_duplications_no_losses','S hS R hp hD'),
 ('Conservation','copy_conservation','R hS a'),
 ('Conservation','unpaired_duplication','hS R hp P'),
 ('Optimal','baseline_cost','S d l c'),
 ('Optimal','optimal_lower_bound','S hS d l c hd hl hc R hp P'),
 ('Optimal','exact_optimum','S hS d l c hd hl hc'),
 ('Optimal','strict_improvement_iff','S d c'),
 ('Sharp','every_discount_fails','d l c hc hcd hl'),
 ('Sharp','positive_unbounded_gap','k'),
 ('Sharp','zero_conversion_optimum','S hS l hl'),
 ('Sharp','uniform_lca_iff','d l c hd hl hc'),
 ('ConeNormalize','normalize','R P'),
 ('ConeNormalize','weighted_normalization','R P d l c hd hl hcd'),
 ('ConeModel','normal_iff_lca_mapped','R hS'),
 ('ConeSharp','normal_doubled_no_losses','S hS R hn hp'),
 ('ConeSharp','general_lca_weight_iff','d l c hd hl hc'),
 ('ConeFinite','normal_costs_finite','S G d l c'),
 ('ConeFinite','optimal_lca_exists','S G hS hG d l c hd hl hcd'),
 ('ConeFinite','general_optimal_lca_iff','d l c hd hl hc'),
 ('ConeFamily','doubled_duplication_bound_iso','R hS hp'),
 ('ConeFamily','minimum_duplications_no_losses_iso','S hS R hp hD'),
 ('ConeFamily','unpaired_duplication_iso','hS R hp P'),
 ('ConeFamily','optimal_lower_bound_iso','S hS d l c hd hl hc R hp P'),
 ('ConeFamily','exact_optimum_unordered','S hS d l c hd hl hc'),
 ('ConeFamily','every_discount_fails_unordered','d l c hc hcd hl'),
 ('ConeFamily','positive_unbounded_gap_unordered','k'),
 ('ConeFamily','zero_conversion_optimum_unordered','S hS l hl'),
 ('ConeFamily','uniform_lca_unordered_iff','d l c hd hl hc'),
]

def build(solution):
    header='import WeightedConversion.'+('Main' if solution else 'ConeDefs')+'\n\n'
    header+='namespace WeightedConversionChallenge\nopen WeightedConversion Tree History Cone\n'
    header+='variable {α : Type*} [DecidableEq α]\n\n'
    bodies=[]
    for module,name,args in TARGETS:
        text=(ROOT/'WeightedConversion'/f'{module}.lean').read_text()
        start=text.index('theorem '+name+' ')
        end=text.index(':= by',start)
        signature=text[start:end]
        prefix='WeightedConversion.'+('Cone.' if module.startswith('Cone') else '')
        body='exact '+prefix+name+' '+args if solution else 'sorry'
        bodies.append(signature+':= by\n  '+body+'\n')
    return header+'\n'.join(bodies)+'\nend WeightedConversionChallenge\n'


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    dest=ROOT/'palomar'/'WeightedConversion'
    for solution in (False,True):
        path=dest/('Solution.lean' if solution else 'Challenge.lean')
        expected=build(solution)
        if args.check:assert path.read_text()==expected,str(path)+' has drifted'
        else:path.write_text(expected)
    cfg={
        'challenge_module':'WeightedConversion.Challenge',
        'solution_module':'WeightedConversion.Solution',
        'theorem_names':['WeightedConversionChallenge.'+n for _,n,_ in TARGETS],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }
    path=dest/'comparator.json'
    text=json.dumps(cfg,indent=2)+'\n'
    if args.check:assert path.read_text()==text
    else:path.write_text(text)
    print(f'{len(TARGETS)} exact Challenge/Solution targets: '+('checked' if args.check else 'generated'))

if __name__=='__main__':main()
