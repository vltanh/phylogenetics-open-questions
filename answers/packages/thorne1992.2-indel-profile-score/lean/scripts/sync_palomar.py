#!/usr/bin/env python3
"""Synchronize independent statements, exact source replay, audit and Comparator targets."""
from pathlib import Path
import re,json,argparse
ROOT=Path(__file__).resolve().parents[1]
DIR=ROOT/'palomar/IndelProfile'
MODULES=['Homogeneity','Interior','Boundary']
TARGETS=[
'kernel_homogeneous','likelihood_scale','scalePolynomial_derivative','scale_stationary_iff',
'decay_bounds','physical_time_pos','scalePoint_eventually_feasible','interior_local_max_ratio',
'lineageSum_eq_oneRow','logRemainder_neg','survival_direction_derivative',
'oneRow_direction_derivative','oneRow_score_identity','oneRow_score_ne_zero','oneRow_not_local_max',
'conditionalCurve_eventually_physical','oneRow_not_local_max_on',
'empiricalContrast_formula','empiricalContrast_neg','conditional_witness_survival','conditional_witness_gap',
'singleton_lower',
'shift_comparison',
'shift_first',
'finite_profile_loss',
'exponential_profile_loss',
'counts_shifted',
'counts_pooled',
'no_change_identity',
'fragment_profile_gap',
'site_expansion',
'site_lower',
'site_profile_gap']

def namespace_body(s):
    return s.split('namespace IndelProfile\n',1)[1].rsplit('end IndelProfile',1)[0]

def generated():
    defs=namespace_body((ROOT/'IndelProfile/Defs.lean').read_text())
    sources=[namespace_body((ROOT/f'IndelProfile/{m}.lean').read_text()) for m in MODULES]
    headers={}
    for source in sources:
        for mat in re.finditer(r'^theorem (\w+)\b',source,re.M):
            name=mat.group(1);end=source.index(':=',mat.end())
            headers[name]=source[mat.start():end].rstrip()
    assert all(t in headers for t in TARGETS)
    opening='import Mathlib\n\nnoncomputable section\n\nnamespace IndelProfileChallenge\n'
    challenge=opening+defs+'\n/- The following holes are intentional challenge targets only. -/\n\n'
    challenge+='\n\n'.join(headers[t]+' := by\n  sorry' for t in TARGETS)
    challenge+='\n\nend IndelProfileChallenge\n'
    solution=opening+defs+'\n'.join(sources)+'\nend IndelProfileChallenge\n'
    comparator={'challenge_module':'IndelProfile.Challenge','solution_module':'IndelProfile.Solution',
     'theorem_names':['IndelProfileChallenge.'+t for t in TARGETS],
     'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
     'enable_nanoda':True}
    audit='import IndelProfile.Main\n\n'+''.join('#print axioms IndelProfile.'+t+'\n' for t in TARGETS)
    return {DIR/'Challenge.lean':challenge,DIR/'Solution.lean':solution,
      DIR/'comparator.json':json.dumps(comparator,indent=2)+'\n',ROOT/'scripts/Audit.lean':audit}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    expected=generated()
    if args.check:
        for path,content in expected.items():assert path.read_text()==content,f'Out of sync: {path}'
    else:
        for path,content in expected.items():path.write_text(content)
    for path in [*ROOT.glob('IndelProfile/*.lean'),DIR/'Solution.lean']:
        text=path.read_text()
        # Ignore comments before checking proof commands.
        text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b',text),path
    print(json.dumps({'targets':len(TARGETS),'definitions_synchronized':True,
                      'proof_source_replay_identical':True,'admissions_in_solution':0}))
