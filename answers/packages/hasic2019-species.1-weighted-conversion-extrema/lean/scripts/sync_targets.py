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
 ('GeneralMarks','reduced_duplication_bound','R hl hr hp'),
 ('GeneralBound','bounded_capped_history','hS R P hLive d l c hd hl hc'),
 ('GeneralFinite','bounded_costs_finite','S G d l c'),
 ('GeneralFinite','optimal_exists','S G hS hG d l c hd hl hc'),
 ('GeneralCost','cellCost_le','d l c D L C hD hL'),
 ('GeneralCost','cellCost_attained','d l c D L'),
 ('GeneralCost','cellCost_add_both','d l c D L a'),
 ('GeneralCost','transitionCost_le','d l c hd hl hc q k r h t hbal'),
 ('GeneralCost','transitionCost_formula','d l c q k r'),
 ('FrontierCost','price_le_pairing','Rs P d l c'),
 ('FrontierCost','price_attained','Rs d l c'),
 ('FrontierTerminal','terminal_lower_bound','Rs F k hr d l c hd hl hc'),
 ('FrontierTerminal','terminal_realization','a F k hF d l c'),
 ('Frontier','transition_realization','hcut Ps Qs hroutes Ls Rs k r hL hR hseed'),
 ('Frontier','transition_decomposition','Fs hF hc'),
 ('FrontierDP','dp_sound','hS h'),
 ('FrontierDP','root_sound','hS h'),
 ('FrontierDP','dp_complete','d l c hd hl hc S'),
 ('FrontierDP','root_complete','hS R P hp d l c hd hl hc'),
 ('FrontierDP','exact_frontier_optimum','S G hS hG d l c hd hl hc'),
]

def namespace(module):
    if module.startswith('Cone'):return 'Cone.'
    if module=='GeneralMarks':return 'General.Marked.'
    if module.startswith('General'):return 'General.'
    if module.startswith('Frontier'):return 'Frontier.'
    return ''

def build(solution):
    header='import WeightedConversion.'+('Main' if solution else 'FrontierDPDefs')+'\n\n'
    header+='namespace WeightedConversionChallenge\nopen WeightedConversion WeightedConversion.Tree WeightedConversion.History WeightedConversion.Cone\n'
    header+='local notation "Tree" => WeightedConversion.Tree\n'
    header+='variable {α : Type*} [DecidableEq α]\n\n'
    bodies=[]
    for module,name,args in TARGETS:
        text=(ROOT/'WeightedConversion'/f'{module}.lean').read_text()
        start=text.index('theorem '+name+' ')
        end=text.index(':= by',start)
        signature=text[start:end]
        prefix='WeightedConversion.'+namespace(module)
        body='exact '+prefix+name+' '+args if solution else 'sorry'
        scope=''
        if module.startswith('General'):
            scope='open WeightedConversion.General'+(' WeightedConversion.General.Marked' if module=='GeneralMarks' else '')+' in\n'
        elif module.startswith('Frontier'):
            scope='open WeightedConversion.Frontier in\n'
        bodies.append(scope+signature+':= by\n  '+body+'\n')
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
    audit='import WeightedConversion.Main\n\n'+''.join(
        '#print axioms WeightedConversion.'+namespace(m)+n+'\n' for m,n,_ in TARGETS)
    audit_path=ROOT/'scripts/Audit.lean'
    if args.check:assert audit_path.read_text()==audit,'Axiom-audit source has drifted'
    else:audit_path.write_text(audit)
    print(f'{len(TARGETS)} exact Challenge/Solution targets: '+('checked' if args.check else 'generated'))

if __name__=='__main__':main()
