#!/usr/bin/env python3
"""Generate independent Challenge/Solution; --check audits exact source replay."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'CombFitch'
OUT=ROOT/'palomar'/'CombFitch'
TARGETS=[
 'pathProduct_exp','merge_pushforward','comb_factorization','comb_accuracy',
 'collapsed_accuracy_closed','exact_error','finite_error_bound','gain_bounds',
 'defect_energy','coord_defect','prefix_bound','saturation_iff',
 'saturation_forces_growth','collapsed_joint_limit','gain_le_constant',
 'gain_ge_constant','gain_minimum_iff','gain_maximum_iff','burst_bound',
 'hard_star_three_gap','hard_star_three_strict','binary_resolution_gap']

def body(path):
    t=path.read_text()
    return t.split('namespace CombFitch',1)[1].rsplit('end CombFitch',1)[0].strip()

def make():
    definitions=body(LIB/'Defs.lean')
    proofs='\n\n'.join(body(LIB/f'{n}.lean') for n in ['Finite','Bounds','Limits'])
    signatures={}
    for m in re.finditer(r'^theorem\s+(\w+)\b',proofs,re.M):
        end=proofs.index(':= by',m.start())
        signatures[m.group(1)]=proofs[m.start():end].rstrip()
    assert len(signatures)==len(re.findall(r'^theorem ',proofs,re.M))
    start='import Mathlib\n\nnoncomputable section\n\nnamespace CombFitchChallenge\n\n'
    end='\n\nend CombFitchChallenge\n'
    challenge=start+definitions+'\n\n'+ '\n\n'.join(signatures[n]+' := by sorry' for n in TARGETS)+end
    solution=start+definitions+'\n\n'+proofs+end
    config={
      'challenge_module':'CombFitch.Challenge','solution_module':'CombFitch.Solution',
      'theorem_names':['CombFitchChallenge.'+n for n in TARGETS],
      'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
    audit='import CombFitch.Main\n\n'+ '\n'.join('#print axioms CombFitch.'+n for n in TARGETS)+'\n'
    return {'Challenge.lean':challenge,'Solution.lean':solution,
            'comparator.json':json.dumps(config,indent=2)+'\n'},audit,len(signatures)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    files,audit,count=make()
    if args.check:
        for name,text in files.items(): assert (OUT/name).read_text()==text, name+' drift'
        assert (ROOT/'scripts/Audit.lean').read_text()==audit
        for p in list(LIB.glob('*.lean'))+[OUT/'Solution.lean']:
            code=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
            code=re.sub(r'--[^\n]*','',code)
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',code),str(p)
        assert (OUT/'Challenge.lean').read_text().count(':= by sorry')==len(TARGETS)
    else:
        for name,text in files.items(): (OUT/name).write_text(text)
        (ROOT/'scripts/Audit.lean').write_text(audit)
    print(json.dumps({'targets':len(TARGETS),'library_theorems':count,
                      'exact_independent_definition_copy':True,'exact_solution_proof_replay':True,
                      'script_invokes_lean':False,'mode':'check' if args.check else 'generate'},indent=2))
if __name__=='__main__': main()
