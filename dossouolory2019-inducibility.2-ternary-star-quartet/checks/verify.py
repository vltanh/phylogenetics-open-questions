#!/usr/bin/env python3
"""Source alignment, exact closed counts and metadata; never invokes Lean."""
from pathlib import Path
from fractions import Fraction as F
import argparse
import json
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]

def strip_comments(text):
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0,'unclosed block comment'
    return ''.join(out)

def source_check():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_targets.py'),'--check'],check=True)
    files=sorted((ROOT/'lean/QFour').glob('*.lean'))+[ROOT/'lean/palomar/QFour/Solution.lean']
    for file in files:
        text=strip_comments(file.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text),file
        assert text.rstrip().endswith(('end QFour','end QFourChallenge')),file
    ch=strip_comments((ROOT/'lean/palomar/QFour/Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b',ch))==19
    assert re.findall(r'^import (.+)$',ch,re.M)==['Mathlib']
    cfg=json.loads((ROOT/'lean/palomar/QFour/comparator.json').read_text())
    assert len(cfg['theorem_names'])==len(set(cfg['theorem_names']))==19
    assert cfg['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    for file in ROOT.rglob('*'):
        if file.is_file() and file.suffix in {'.lean','.tex','.md','.py','.yaml','.json','.toml'}:
            assert not any(ord(c)<32 and c not in '\n\r\t' for c in file.read_text()),file
    return {'library_modules':len(files)-1,'exact_targets':19,
            'library_or_solution_holes':0,'challenge_holes':19,
            'Lean_elaboration_and_kernel_check':'not run'}

def complete_check():
    # Direct coupled recurrences, independently compared with all closed formulas.
    n,s,q=1,0,0
    for h in range(13):
        assert s==F(n**3-n,24)
        assert q==F(n**4,312)-F(n*n,24)+F(n,26)
        s_next=3*s+n**3
        q_next=3*q+6*n*s
        w_count=q+q_next+3*n*s+n*s_next
        N=4*n
        assert w_count==F(59*N**4,9984)-F(N*N,24)+F(N,26)
        n,s,q=3*n,s_next,q_next
    return {'complete_heights_checked':13,'maximum_height':12,
            'formulas':'S3 count, Q4 count, extremal W_h count'}

def metadata_check():
    import yaml
    import jsonschema
    path=ROOT/'lean/palomar/QFour/formalization.yaml'
    meta=yaml.safe_load(path.read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(meta,schema)
    targets=json.loads((ROOT/'lean/palomar/QFour/comparator.json').read_text())['theorem_names']
    assert [x['lean'] for x in meta['alignment']['statements']]==targets
    assert meta['status']['sorry_count']==meta['status']['sorry_in_definitions']==0
    assert meta['status']['axioms']==[]
    return {'official_schema':'v0.4','result':'valid','aligned_targets':len(targets)}

def main():
    p=argparse.ArgumentParser();p.add_argument('--source-only',action='store_true')
    p.add_argument('--record',action='store_true');args=p.parse_args()
    result={'source':source_check()}
    if not args.source_only:
        result['exact_closed_counts']=complete_check()
        result['metadata']=metadata_check()
    if args.record:
        (ROOT/'checks/verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
