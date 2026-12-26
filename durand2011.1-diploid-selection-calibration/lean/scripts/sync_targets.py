#!/usr/bin/env python3
"""Generate/check independent Palomar interfaces from reviewed theorem signatures.

This is a static identity check, not a Lean typecheck or Comparator run.
"""
from pathlib import Path
import argparse, json, re
ROOT=Path(__file__).resolve().parents[1]
DEFS=ROOT/'DSelection/Defs.lean'
MAINS=[ROOT/'DSelection/Main.lean', ROOT/'DSelection/FiniteLoci.lean']
PAL=ROOT/'palomar/DSelection'
BEGIN='-- BEGIN SHARED DEFINITIONS'
END='-- END SHARED DEFINITIONS'


def artifacts():
    definitions=DEFS.read_text().split(BEGIN,1)[1].split(END,1)[0]
    targets=[]
    for implementation in MAINS:
        targets+=re.findall(r'^theorem\s+(\w+)([\s\S]*?) := by\n',implementation.read_text(),re.M)
    prefix='open scoped BigOperators\nopen DSelection\nnamespace DSelectionChallenge\n\n'
    challenge='import Mathlib\n\n'+BEGIN+definitions+END+'\n\n'+prefix
    solution='import DSelection.FiniteLoci\n\n'+prefix
    for name,tail in targets:
        statement='theorem '+name+tail
        challenge+=statement+' := by\n  sorry\n\n'
        solution+=statement+' := by\n  apply DSelection.'+name+' <;> assumption\n\n'
    challenge+='end DSelectionChallenge\n'
    solution+='end DSelectionChallenge\n'
    comparator={'challenge_module':'DSelection.Challenge','solution_module':'DSelection.Solution',
        'theorem_names':['DSelectionChallenge.'+name for name,_ in targets],
        'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True}
    audit='import DSelection.FiniteLoci\n\n'+''.join('#print axioms DSelection.'+n+'\n' for n,_ in targets)
    return {PAL/'Challenge.lean':challenge,PAL/'Solution.lean':solution,
        PAL/'comparator.json':json.dumps(comparator,indent=2)+'\n',ROOT/'scripts/Audit.lean':audit},targets


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    outputs,targets=artifacts()
    for path,content in outputs.items():
        if args.write:path.write_text(content)
        assert path.read_text()==content, f'Interface out of sync: {path}'
    for path in (DEFS,*MAINS,PAL/'Solution.lean'):
        text=re.sub(r'/\-[\s\S]*?\-/','',path.read_text())
        text=re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',text),path
    meta=PAL/'formalization.yaml'
    if meta.exists():
        import yaml
        data=yaml.safe_load(meta.read_text())
        assert data['version']=='v0.4'
        assert data['status']['sorry_count']==0
        names=set(n for n,_ in targets)
        metadata_names=[row['lean'].split('.')[-1] for row in data['alignment']['statements']]
        assert len(metadata_names)==len(set(metadata_names)), 'Duplicate metadata target'
        assert set(metadata_names)==names, 'Metadata and target inventories differ'
    print(json.dumps({'status':'PASS','targets':len(targets),'definitions':'byte-identical',
        'interfaces':'same signatures','proof_admissions':0,'Lean_compiled':False},indent=2))

if __name__=='__main__':main()
