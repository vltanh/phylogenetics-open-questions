#!/usr/bin/env python3
"""Static consistency checks only: this script does not compile or verify Lean."""
from pathlib import Path
import argparse, importlib.util, json, re
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('sync_palomar',ROOT/'lean/scripts/sync_palomar.py')
sync=importlib.util.module_from_spec(spec);spec.loader.exec_module(sync)

def strip_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s[i:i+2]=='/-':depth+=1;i+=2;continue
        if depth and s[i:i+2]=='-/':depth-=1;i+=2;continue
        if depth:i+=1;continue
        if s[i:i+2]=='--':
            end=s.find('\n',i);i=len(s) if end<0 else end;continue
        out.append(s[i]);i+=1
    assert depth==0
    return ''.join(out)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--schema',type=Path)
    args=parser.parse_args()
    dest=ROOT/'lean/palomar/TreeChildDCHardness'
    expected=sync.expected_modules()
    assert (dest/'Challenge.lean').read_text()==expected[0], 'Challenge has drifted'
    assert (dest/'Solution.lean').read_text()==expected[1], 'Solution has drifted'
    proof_files=sorted((ROOT/'lean/TreeChildDCHardness').glob('*.lean'))+[dest/'Solution.lean']
    for f in proof_files:
        code=strip_comments(f.read_text())
        assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b',code), str(f)
        assert 'TreeChildDCHardness.Challenge' not in code, str(f)
    challenge=strip_comments(expected[0]);assert len(re.findall(r'\bsorry\b',challenge))==len(sync.TARGETS)
    config=json.loads((dest/'comparator.json').read_text())
    names=['TreeChildDCHardnessChallenge.'+n for n,_,_ in sync.TARGETS]
    assert config['theorem_names']==names
    assert config['definition_names']==[]
    assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    meta=json.loads((dest/'formalization.yaml').read_text())
    assert [x['lean'] for x in meta['alignment']['statements']]==names
    assert meta['status']['sorry_count']==0
    assert meta['status']['compilation']=='passed'
    assert meta['status']['comparator']=='passed with NanoDa and Lean default kernels; all 26 original targets'
    schema_status='not requested'
    if args.schema:
        import jsonschema
        jsonschema.validate(meta,json.loads(args.schema.read_text()))
        schema_status='official v0.4 passed'
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    paper=(ROOT/'docs/paper.tex').read_text()
    assert 'The pinned Lean build passes.' in paper
    assert 'repeated species labels allowed' in paper
    report={'proof_modules':len(proof_files)-1,'palomar_targets':len(names),'proof_admissions':0,
        'challenge_placeholders':len(names),'schema':schema_status,'lean_execution_by_this_check':False,'reported_lean_compilation':meta['status']['compilation'],'status':'passed'}
    print(json.dumps(report))
if __name__=='__main__':main()
