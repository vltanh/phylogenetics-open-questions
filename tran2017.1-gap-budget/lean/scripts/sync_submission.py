#!/usr/bin/env python3
"""Generate/check independent Challenge and Solution from the reviewed library.

Both import Mathlib only. Challenge has intentional target holes; Solution
replays all definitions and all supplied proofs under the same namespace.
No theorem implementation is shared through a project import.
"""
from pathlib import Path
import argparse, json, re
ROOT=Path(__file__).resolve().parents[1]

def body(path):
    s=path.read_text()
    start=s.index('namespace GapBudget\n')+len('namespace GapBudget\n')
    stop=s.rindex('\nend GapBudget')
    return s[start:stop].strip()+'\n'

def outputs():
    defs=body(ROOT/'GapBudget/Defs.lean')
    proofs=body(ROOT/'GapBudget/Main.lean')
    blocks=re.findall(r'-- BEGIN TARGET (\w+)\n(.*?)\n-- END TARGET \1',proofs,re.S)
    names=[name for name,_ in blocks]
    if len(names)!=len(set(names)) or not names:
        raise ValueError('Missing/duplicate target marker')
    signatures=[]
    for name,block in blocks:
        signature=re.split(r':=\s*by\b',block,maxsplit=1)[0].rstrip()
        if not signature.startswith('theorem '+name+' ' ) and not signature.startswith('theorem '+name+' :'):
            raise ValueError(name)
        signatures.append(signature+' := by\n  sorry\n')
    head='import Mathlib\n\nnamespace GapBudgetChallenge\n\n'
    tail='\nend GapBudgetChallenge\n'
    definitions=re.findall(r'^(?:def|inductive)\s+(\w+)',defs,re.M)
    out={
      ROOT/'palomar/GapBudget/Challenge.lean':head+defs+'\n'+'\n'.join(signatures)+tail,
      ROOT/'palomar/GapBudget/Solution.lean':head+defs+'\n'+proofs+tail,
      ROOT/'palomar/GapBudget/comparator.json':json.dumps({
        'challenge_module':'GapBudget.Challenge','solution_module':'GapBudget.Solution',
        'theorem_names':['GapBudgetChallenge.'+n for n in names],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True},indent=2)+'\n',
      ROOT/'scripts/Audit.lean':'import GapBudget.Main\n\n'+''.join('#print axioms GapBudget.'+n+'\n' for n in names),
      ROOT/'palomar/GapBudget/source-audit.json':json.dumps({
        'target_count':len(names),'targets':names,
        'fixed_definitions':definitions,
        'definition_names_is_empty':'Fixed definitions are concrete, not Comparator definition holes.',
        'challenge_imports':['Mathlib'],'solution_imports':['Mathlib'],
        'challenge_holes':len(names),'solution_admissions':0,'custom_axiom_declarations':0,
        'lean_compiled':False,'kernel_checked':False,'comparator_run':False,'nanoda_run':False,
        'external_submission':False},indent=2)+'\n'
    }
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    for path,expected in outputs().items():
        if a.check:
            if not path.exists() or path.read_text()!=expected:
                raise SystemExit('Generated file differs: '+str(path))
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(expected)
    for file in [ROOT/'GapBudget/Defs.lean',ROOT/'GapBudget/Main.lean',ROOT/'palomar/GapBudget/Solution.lean']:
        s=file.read_text()
        if re.search(r'\b(sorry|admit|native_decide)\b',s) or re.search(r'^\s*(axiom|unsafe)\b',s,re.M):
            raise SystemExit('Forbidden declaration/admission in '+str(file))
    print('Independent definition replay, theorem signatures and admission scan passed; no Lean compilation.')
if __name__=='__main__':main()
