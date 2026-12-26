#!/usr/bin/env python3
"""Generate/check independent Palomar statement copies from the reviewed declarations."""
from pathlib import Path
import re, json, argparse
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'raw_true_formula':'x y',
 'raw_false_formula':'x y',
 'raw_other_false_formula':'x y',
 'actual_pendant_formula':"i hx hx' hy",
 'actual_mean_pendant_formula':"hx hx' hy",
 'quartet_gap':'x y',
 'pendant_positive':"hx hx' hy",
 'exact_threshold_interval':'hd',
 'separation':"hz hz' hy hy'",
 'rate_uniform_iff':'ht hs',
 'no_other_percentage':'ht hs',
 'saturation_limits':'ht hs',
 'true_derivative':'t s',
 'pendant_derivative':'t s',
 'finite_mixture_separation':'I w z y hw hz hy hpos',
 'finite_mixture_pendant':'I w x y hw hx hy',
 'robust_threshold':'hp hf hd hgapF hgapP hε',
 'unequal_pendant_obstruction':'',
 'unequal_geometry_certificate':'',
 'unequal_length_certificate':'',
 'balanced_true_formula':'x z y',
 'balanced_false_formulas':'x z y',
 'balanced_actual_pendant_formula':'i x z y',
 'balanced_actual_mean_formula':'x z y',
 'balanced_cross_mean_formula':'x z y',
 'balanced_separation':"hu hu' hv hv' hy hy'",
 'balanced_rate_strict':'ha hb hr hs',
 'balanced_rate_uniform_iff':'ha hb hs',
 'balanced_percentage_iff':'ha hb hs',
 'balanced_saturation_limits':'ha hb hs',
 'balanced_true_derivative':'a b s',
 'balanced_cross_derivative':'a b s',
 'balanced_same_derivative':'a b s',
 'balanced_mean_right_slope':'a b s',
 'balanced_mixture_bounds':'I w x z y hw',
 'balanced_finite_mixture_separation':'I w u v y hw hu hv hy hpos',
}
SOURCES='\n'.join(p.read_text() for p in sorted((ROOT/'RateThreshold').glob('*.lean')))
heads={}
for name in TARGETS:
    match=re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by\b',SOURCES,re.M)
    if not match:raise SystemExit('Missing declaration '+name)
    heads[name]=match.group(0)[:-len(' := by')]
base='\nset_option autoImplicit false\nopen Filter\nopen scoped Topology\nopen RateThreshold\n\nnamespace RateThresholdChallenge\n\n'
challenge='import RateThreshold.Defs\n'+base+'\n\n'.join(heads[n]+' := by\n  sorry' for n in TARGETS)+'\n\nend RateThresholdChallenge\n'
solution='import RateThreshold.Main\n'+base+'\n\n'.join(heads[n]+' := by\n  exact RateThreshold.'+n+(' '+TARGETS[n] if TARGETS[n] else '') for n in TARGETS)+'\n\nend RateThresholdChallenge\n'
for label,body in [('Challenge',challenge),('Solution',solution)]:
    names=re.findall(r'^theorem ([A-Za-z0-9_]+)\b',body,re.M)
    if len(names)!=len(TARGETS) or len(set(names))!=len(names) or names!=list(TARGETS):
        raise SystemExit('Duplicate, missing, or reordered declarations in '+label)
config={'challenge_module':'RateThreshold.Challenge','solution_module':'RateThreshold.Solution','theorem_names':['RateThresholdChallenge.'+n for n in TARGETS],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
outputs={ROOT/'palomar/RateThreshold/Challenge.lean':challenge,ROOT/'palomar/RateThreshold/Solution.lean':solution,ROOT/'palomar/RateThreshold/comparator.json':json.dumps(config,indent=2)+'\n',ROOT/'scripts/Audit.lean':'import RateThreshold.Main\n\n'+'\n'.join('#print axioms RateThreshold.'+n for n in TARGETS)+'\n'}
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
for p,s in outputs.items():
    if args.check:
        if not p.exists() or p.read_text()!=s: raise SystemExit('Out of sync: '+str(p))
    else:p.write_text(s)
print(('PASS: ' if args.check else 'WROTE: ')+str(len(TARGETS))+' exact target copies')
