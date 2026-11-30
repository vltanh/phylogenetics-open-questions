#!/usr/bin/env python3
"""Generate/check independent Palomar statement copies, including inline and term proofs."""
from pathlib import Path
import re,json,argparse
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
'all_sextet_supports_six':'',
'row_keys_valid':'',
'star_keys_valid':'',
'map_key_support':'lab k',
'mapped_support_six':'lab hinj k hk',
'mapped_support_subset':'lab k',
'cycle_zero':'w lab h',
'zero_table':'w h',
'candidate_iff':'U S hS Q hQU hQ',
'sparse_omission_exact':'U S hS w hw lab hinj hlab hmiss',
'unique_owner':'S rank hrank Q h',
'unique_extension':'T Q hT hQ hTQ',
'candidate_visits_exact':'U S hS',
'candidate_count_bound':'U S hS',
'evaluation_budget':'U S hS',
 'total_probe_budget':'U S hS',
 'constant_table':'c hc',
 'septets_per_support':'Q hQ',
 'owner_probes_per_support':'Q hQ',
 'dense_output_count':'U',
 'cycle_star':'q i',
 'star_formula':'q',
 'star_positive_iff':'q hq',
 'dna_star_bridge':'',
 'dna_counterexample':'',
 'dna_zero_initial_sextets':'',
'finite_min_mem':'S hS',
'finite_min_le':'S v hv',
'right_minimum_le':'f T D E hDE hD',
'right_minimum_witness':'f T E hE',
'right_minimum_nonnegative':'f hf T E hE',
'extension_gap_nonnegative':'f T D x hD',
'gap_mem_full':'f A B T D x hTA hT hDB hD hxA hxT',
'positive_full_gap':'f A B T D x hTA hT hDB hD hxA hxT hpos',
'positive_certificate_weight':'f hf A B T D hA hTA hT hDB hD hpos',
'full_split_decoder':'f U A B T D hAB hU hTA hT hDB hD hmin hpos',
'mem_full_certificates':'U T D r hrU',
'full_certificate_exists':'f hf U A r hAU hrA hA hB hpos',
'full_certificate_count':'U r hr',
'positive_balanced_covered':'f hf U r',
'positive_full_count_sparse':'f hf U r',
'positive_full_count':'f hf U r hr',
'positive_certificate_count':'f U r hr',
'full_decode_probe_budget':'f U r hr',
'full_verification_probe_budget':'f U r hr',
}
s='\n\n'.join((ROOT/('SparseSeptet/'+name+'.lean')).read_text()
               for name in ('Main','Full'))
source_names=re.findall(r'^theorem ([A-Za-z0-9_]+)\b',s,re.M)
if source_names!=list(TARGETS) or len(source_names)!=45:
    raise SystemExit('Public declaration inventory changed; review TARGETS before generating.')
heads={}
for name in TARGETS:
    # These reviewed theorem headers have no local definitions. Stop at the FIRST
    # assignment token, regardless of newline, inline `by`, or a direct term proof.
    match=re.search(r'^(theorem '+re.escape(name)+r'\b[\s\S]*?)\s:=\s*',s,re.M)
    if not match: raise SystemExit('Missing declaration '+name)
    header=match.group(1)
    if len(re.findall(r'^theorem\b',header,re.M))!=1:
        raise SystemExit('Header swallowed another declaration: '+name)
    heads[name]=header
base='\nset_option autoImplicit false\nopen SparseSeptet\n\nnamespace SparseSeptetChallenge\n\n'
challenge='import SparseSeptet.FullDefs\n'+base+'\n\n'.join(heads[n]+' := by\n  sorry' for n in TARGETS)+'\n\nend SparseSeptetChallenge\n'
solution='import SparseSeptet.Main\n'+base+'\n\n'.join(heads[n]+' := by\n  exact SparseSeptet.'+n+(' '+TARGETS[n] if TARGETS[n] else '') for n in TARGETS)+'\n\nend SparseSeptetChallenge\n'
for label,body in [('Challenge',challenge),('Solution',solution)]:
    names=re.findall(r'^theorem ([A-Za-z0-9_]+)\b',body,re.M)
    if len(names)!=45 or len(set(names))!=45 or names!=list(TARGETS):
        raise SystemExit('Duplicate, missing, or reordered declarations in '+label)
config={'challenge_module':'SparseSeptet.Challenge','solution_module':'SparseSeptet.Solution','theorem_names':['SparseSeptetChallenge.'+n for n in TARGETS],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
outputs={ROOT/'palomar/SparseSeptet/Challenge.lean':challenge,ROOT/'palomar/SparseSeptet/Solution.lean':solution,ROOT/'palomar/SparseSeptet/comparator.json':json.dumps(config,indent=2)+'\n',ROOT/'scripts/Audit.lean':'import SparseSeptet.Main\n\n'+'\n'.join('#print axioms SparseSeptet.'+n for n in TARGETS)+'\n'}
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
for p,body in outputs.items():
    if args.check:
        if not p.exists() or p.read_text()!=body:raise SystemExit('Out of sync: '+str(p))
    else:p.write_text(body)
print(('PASS: ' if args.check else 'WROTE: ')+'45 unique exact target copies')
