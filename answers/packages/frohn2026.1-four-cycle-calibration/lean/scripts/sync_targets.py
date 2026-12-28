#!/usr/bin/env python3
"""Generate and check the paper targets against their Lean declarations."""
from pathlib import Path
import argparse,re,json
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
'kernel_nonnegative':"ht ht' x y",
'root_on_ab_identity':'s t x y',
'literal_normalization':'a b c d g p',
'literal_correlation_formulas':'a b c d g p i',
'literal_product_formulas':'a b c d g p i',
'ordinary_tree_product_formula':'a b c d p i',
'product_gap_identities':'a b c d g',
'positive_cycle_products':"ha ha' hb hb' hc hd hg hg'",
'mixture_law_nonnegative':"p ha ha' hb hb' hc hc' hd hd' hg hg' hp s₀ s₁ s₂ s₃",
'gap_comparisons':'hx hy hz',
'complete_cycle_region':'hx hy hz',
'sorted_distance_sums':'hz hzx hzy',
'scale_invariant_region':'hk',
'symmetric_identities':'q r g',
'symmetric_phase':"hq hq' hr hg hg'",
'uniform_failure_family':"hq hq' hg hg'",
'exact_wrong_tree_witness':'',
'source_cycle_call':'h',
'source_tree_call':'h hxy',
'source_treeX_call':'h hyx',
'source_tie_call':'h',
'witness_algorithm_output':'',
'bounded_product_error':'hη hb hA haA hbB',
'correlation_error_from_hamming':'he',
'pair_product_error':'hη hr hR he i',
'minimum_error':'hx hy hz',
'middle_error':'hx hy hz',
'cycle_gap_error':'hx hy hz',
'ordered_cycle_gap':'hzx hzy',
'scaled_cycle_gap':'hk hzx hzy',
'ordinary_tree_gap':"hk ht ht'",
'repair_certificate':'hx hy hz',
'repair_excluded_pair':'hx hy hz hgap',
'repair_certified_pair':'hx hy hz hgap',
'repair_tree_split':'hx hy hz hgap',
'finite_six_event_bound':'μ hμ E F hcover',
'concentration_transfer':'μ hμ observed population Failure k η hgood hHoeffding',
'k3_character_lumping':'w hw j x b',
'uniform_character_pushforward':'j b',
'jc_as_k3':'ρ x y',
'jc_character_fidelity':'ρ j',
'jc_kernel_composition':'ρ σ x y',
'jc_kernel_mixture':'ρ σ g x y',
'jc_mismatch_formula':'ρ',
'jc_corrected_distance':'ρ',
'jc_distance_sum_products':'hρ hσ',
'jc_gap_scaling':'x y z',
'jc_gap_comparisons':'x y z',
'fourth_probability_identity':'L hL',
'literal_fourth_formula':'a b c d g p',
'fourth_gap_identities':'a b c d g',
'ordered_parity_gap':'hk hzx hzy hm',
'sunlet_parity_gap':"ha ha' hb hb' hc hd hg hg' hk",
'matched_product_score_nonpositive':'hm',
'maximum_error':'hx hy hz',
'parity_score_error':'hm hx hy hz',
'parity_certificate':'hm hx hy hz',
'finite_index_event_bound':'μ hμ E F hcover',
'parity_concentration_transfer':'μ hμ observed population Failure k η hgood hHoeffding',
'triangle_literal_normalization':'a b c e g p',
'triangle_law_nonnegative':"p ha ha' hb hb' hc hc' he he' hg hg' hp s₀ s₁ s₂ s₃",
'triangle_literal_correlations':'a b c e g p i',
'triangle_product_formulas':'a b c e g p i',
'correlation_swap_middle':'L i',
'triangle_witness_correlations':'i',
'sunlet_witness_correlations':'i',
'pair_summary_collision':'',
'collision_products':'i',
'collision_parameters_positive':'i',
'triangle_witness_law_positive':'s₀ s₁ s₂ s₃',
'sunlet_witness_law_positive':'s₀ s₁ s₂ s₃',
'collision_pair_marginals':'i x y',
'no_pair_summary_decoder':'f h',
'jc_pair_marginal_collision':'i x y',
'triangle_fourth_moment':'a b c e g p',
'triangle_fourth_is_cherry_product':'a b c e g p',
'triangle_parity_score_nonpositive':'a b c e g p',
'fourth_swap_middle':'L',
'collision_fourth_moments':'',
'collision_site_laws_differ':'',
'star_normalization':'p',
'triangle_star_difference':'a b c e g p s₀ s₁ s₂ s₃',
'triangle_star_criterion':'a b c e g p hp0 hp1 hp23',
'positive_star_parameter_bounds':'α hα i',
'positive_star_triangle_equals_star':'α hα',
'star_law_swap_middle':'α',
'positive_star_swapped_parameters':'α hα i',
'positive_star_swapped_equals_star':'α hα',
'positive_star_law_collision':'α hα',
'full_collision_parameters_positive':'i',
'full_collision_equals_star':'',
'full_collision_swap_equality':'',
'full_collision_normalized':'',
'full_collision_positive':'s₀ s₁ s₂ s₃',
'no_positive_star_full_law_decoder':'α hα f hne',
'positive_star_alignment_likelihood':'α hα k data',
'full_collision_alignment_likelihood':'k data',
'two_label_success_bound':'μ hμ hsum f hne',
'two_label_error_lower_bound':'μ hμ hsum f hne',
'sign_multiplicative':'s t x y',
'displayed_moment':'cut w r s',
'representative_width':"cut w π hπ hπ' l hl hl' D hw hf hc",
'mixed_bridge_zero':'a b c hab flip F U V hF',
'mixed_endpoint':'a b c hab flip F L R T f g h hF hL',
'triangle_signal':"a b c hab A B C hA hB hC g u hm hmx hxy hy hu hb hb' hc hc' hg hg'",
'crossing_signal':'H u hH hHu hu',
'cycle_signal':"a b c d g ha ha' hb hb' hc hc' hd hd' hg hg'",
'triangle_budget':"l g₀ g b c j k L hl hl' hp hg hg' hj hk hb hc",
'cycle_budget':"l u g₀ g x y z i j L hl hl' hu hp hg hL hx hy hz hz'",
'shape_margin':'R Q gap hg p h',
'empirical_log_bound':'Q E η he hv h i',
'mixed_error':'a b c flip F G d h',
'margin_identifies':"gap d hd hg S S' W W' hs hw p hp q",
'reliable_width':"R P E p τ gap η ht hg hg' he hs hv hm herr q",
'correct_prefix':"R P E p target reps hr decodes sound enough τ gap η ht hg hg' he hs hw hm herr",
'all_moments_tail':'μ hk X P hm hi hp η he',
'global_sequence':"μ hk X P hm hi hp R p target reps hr decodes sound enough τ gap η δ ht hg hg' he hs hd hk' hw hshape",
'sufficient_sites':"k hk n τ gap δ ht hg hl hk'",
'calibrated_sequence':"μ hk X P hm hi hp R p target reps hr decodes sound enough l u g₀ δ L D hl hlu hu hg hg' hd hd' hw hshape hsize",
}
source='\n'.join(p.read_text() for p in sorted((ROOT/'FourCycleCalibration').glob('*.lean')))
names=re.findall(r'^theorem (\w+)\b',source,re.M)
SUPPORTING_LEMMAS = {
    'response_sum', 'observe_emit', 'observe_pair_eq', 'observe_total_eq',
    'observe_four_eq', 'observe_mixture', 'observe_triangle', 'cfnKernel_pos',
    'observe_first_eq', 'first_swap_middle', 'marginal_expansion', 'marginal_of_moments',
}
assert not SUPPORTING_LEMMAS.intersection(TARGETS)
assert len(names) == len(set(names))
assert set(names) == set(TARGETS) | SUPPORTING_LEMMAS
heads={}
for n in TARGETS:
 m=re.search(r'^(theorem '+re.escape(n)+r'\b[\s\S]*?)\s:=\s*',source,re.M)
 assert m,n
 h=m.group(1)
 assert len(re.findall(r'^theorem\b',h,re.M))==1,n
 heads[n]=h
base='\nset_option autoImplicit false\nopen FourCycleCalibration Finset MeasureTheory ProbabilityTheory\n\nnamespace FourCycleCalibrationChallenge\n\n'
challenge='module\n\npublic import FourCycleCalibration.GlobalDefs\n\n@[expose] public noncomputable section\n'+base+'\n\n'.join(heads[n]+' := by\n  sorry' for n in TARGETS)+'\n\nend FourCycleCalibrationChallenge\n'
solution='module\n\npublic import FourCycleCalibration.Main\n\n@[expose] public noncomputable section\n'+base+'\n\n'.join(heads[n]+' := by\n  exact FourCycleCalibration.'+n+(' '+TARGETS[n] if TARGETS[n] else '') for n in TARGETS)+'\n\nend FourCycleCalibrationChallenge\n'
for s in (challenge,solution):
 ns=re.findall(r'^theorem (\w+)\b',s,re.M)
 assert ns==list(TARGETS) and len(ns)==len(set(ns))==len(TARGETS)
config={'challenge_module':'FourCycleCalibration.Challenge','solution_module':'FourCycleCalibration.Solution','theorem_names':['FourCycleCalibrationChallenge.'+n for n in TARGETS],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
audit=(ROOT/'scripts/Audit.template.txt').read_text()
audit_imports=['import all FourCycleCalibration.'+p.stem
               for p in sorted((ROOT/'FourCycleCalibration').glob('*.lean'))]
audit_imports.append('import all FourCycleCalibration.Solution')
paper_results='  ['+',\n   '.join('("'+n+'", ``FourCycleCalibration.'+n+')'
                                for n in TARGETS)+']'
solution_results='  ['+',\n   '.join('``FourCycleCalibrationChallenge.'+n
                                   for n in TARGETS)+']'
audit=audit.replace('__IMPORTS__','\n'.join(audit_imports))
audit=audit.replace('__PAPER_RESULTS__',paper_results)
audit=audit.replace('__SOLUTION_RESULTS__',solution_results)
outputs={ROOT/'palomar/FourCycleCalibration/Challenge.lean':challenge,ROOT/'palomar/FourCycleCalibration/Solution.lean':solution,ROOT/'palomar/FourCycleCalibration/comparator.json':json.dumps(config,indent=2)+'\n',ROOT/'scripts/Audit.lean':audit}
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
for p,s in outputs.items():
 if args.check:assert p.read_text()==s,p
 else:p.write_text(s)
print(('PASS' if args.check else 'WROTE')+f': {len(TARGETS)} synchronized targets')
