#!/usr/bin/env python3
"""Generate/check independent submissions from the same source text.

Challenge: Mathlib + exactly copied definitions + exact theorem signatures.
Solution: Mathlib + the same definitions + complete copied library proofs.
No library import is used by either standalone file.
"""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs','Repair','Incidence','Partition','Score','Small','Recovery']
TARGETS=[
 ('Repair','repaired_iff'),('Repair','at_most_three_repairs'),
 ('Partition','singleton_partition_fiber_le_two'),
 ('Incidence','split_deck_lower_bound'),('Incidence','witness_card_symmetry'),
 ('Score','binary_loss_bound'),('Score','ternary_gain_bound'),('Score','score_gap_bound'),
 ('Score','multistate_unique_six'),('Score','multistate_unique_four_states'),
 ('Small','five_tree_count'),('Small','five_witness_certificate'),('Small','five_split_and_deck_counts'),
 ('Small','multistate_unique_five'),('Small','quartet_pattern_certificate'),
 ('Small','quartet_exact_gap'),('Small','quartet_strict_failure'),
 ('Small','quartet_low_score_certificate'),('Small','quartet_at_most_two_tie'),
 ('Recovery','canonical_interface_exists'),('Recovery','multistate_unique_all'),
 ('Recovery','multistate_recovery_local'),
 ('Recovery','low_score_additions_nonnegative'),('Recovery','multistate_unique_with_additions')]

def body(name):
    s=(ROOT/'MultistateParsimony'/f'{name}.lean').read_text()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace('namespace MultistateParsimony\n','').replace('end MultistateParsimony\n','')
    return s.strip()+'\n'

def header(name,theorem):
    s=body(name)
    m=re.search(r'(?m)^theorem '+re.escape(theorem)+r'\b',s)
    assert m,theorem
    return s[m.start():s.index(':= by',m.start())].rstrip()

def render():
    common='import Mathlib\n\nnamespace MultistateParsimonyChallenge\n\n'
    common+=body('Defs')+'\n'
    challenge=common+'\n'.join(header(m,t)+' := by\n  sorry\n' for m,t in TARGETS)
    challenge+='\nend MultistateParsimonyChallenge\n'
    solution=common+'\n'.join(body(m) for m in MODULES[1:])
    solution+='\nend MultistateParsimonyChallenge\n'
    return {'Challenge.lean':challenge,'Solution.lean':solution}

def main():
    args=argparse.ArgumentParser();args.add_argument('--write',action='store_true');args=args.parse_args()
    out=ROOT/'palomar/MultistateParsimony';out.mkdir(parents=True,exist_ok=True)
    for name,text in render().items():
        p=out/name
        if args.write:p.write_text(text)
        else:assert p.read_text()==text,f'{name} differs from source; run --write'
    config={'challenge_module':'MultistateParsimony.Challenge',
      'solution_module':'MultistateParsimony.Solution',
      'theorem_names':['MultistateParsimonyChallenge.'+t for _,t in TARGETS],
      'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    p=out/'comparator.json';want=json.dumps(config,indent=2)+'\n'
    if args.write:p.write_text(want)
    else:assert p.read_text()==want
    audit='import MultistateParsimony.Main\n\n/- Prepared axiom audit; not executed for this draft. -/\n'
    audit+='\n'.join('#print axioms MultistateParsimony.'+t for _,t in TARGETS)+'\n'
    p=ROOT/'scripts/Audit.lean'
    if args.write:p.write_text(audit)
    else:assert p.read_text()==audit
    for m in MODULES:
        # Strip comments before checking forbidden proof constructs.
        text=body(m);text=re.sub(r'/\-.*?\-/','',text,flags=re.S);text=re.sub(r'--.*','',text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),m
    print(f'{len(TARGETS)} exact Challenge/Solution signatures; definitions and proof copies match; no library proof holes. Lean not compiled.')
if __name__=='__main__':main()
